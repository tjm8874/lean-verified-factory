use std::io::{self, BufRead};
#[cfg(not(generated))]
use roundtrip::{generated_sku_portability::MemoryTopology::*, vram_admission::*};
#[cfg(generated)]
use roundtrip::{*, Result::*};

fn main() {
    assert_eq!(usize::BITS, 64);
    for line in io::stdin().lock().lines() {
        let a: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        match *a.as_slice() {
            [0, v,h,x,y,r,s,u] => {
                #[cfg(generated)]
                let t = u == 1;
                #[cfg(not(generated))]
                let t = if u == 1 { UnifiedMemory } else { DiscreteVram };
                let (b,c) = effective_memory_budget(v,h,r,s,t);
                println!("B {b} {c} {}", memory_plan_fits(v,h,x,y,r,s,t));
            }
            [1,free,f,l,p,h,q,a,b,c,d,s,r,i,ctx,n,m] => {
                #[cfg(generated)]
                match solve_vram_plan(free,f,l,p,h,q,a,b,c,d,s,r,i==1,ctx,n,m) {
                    Plan(k,z,t,o,w) => println!("A {k} {z} {t} {o} {w}"),
                    Reject(x,y) => println!("R {x} {y}"),
                    Unsupported(o) => println!("U {o}"),
                }
                #[cfg(not(generated))]
                {
                    let fp = ModelFootprint {
                        fixed_weights_bytes:f, expert_layers:l, bytes_per_expert_layer:p,
                        unembed_bytes:h, cert_head_proxy_bytes:q, kv_bytes_per_token_fp16:a,
                        kv_bytes_per_token_int8:b, kv_bytes_per_token_nvfp4:c,
                        basin_kv_bytes_per_seq:d, peak_scratch_bytes:s, reserve_bytes:r, is_flist:i==1
                    };
                    use KvMode::*;
                    let mode = [DenseFp16,DenseInt8,DenseNvfp4,BasinKv][m];
                    match solve_vram_plan(free,&fp,ctx,n,mode) {
                        AdmissionResult::Admitted(p) => println!("A {} {} {} {} {}",p.resident_layers,
                            p.spilled_layers,p.unembed_tier as usize,p.kv_mode as usize,p.total_used_bytes),
                        AdmissionResult::Rejected{min_required_bytes:x,free_vram_bytes:y} => println!("R {x} {y}"),
                        AdmissionResult::UnsupportedKvMode(o) => println!("U {}",o as usize),
                    }
                }
            }
            _ => panic!(),
        }
    }
}
