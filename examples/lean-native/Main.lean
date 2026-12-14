import Quota.Policy

namespace Quota

@[noinline] def dispatch (used request limit : Nat) : String :=
  if fits used request limit then "allow" else "deny"

end Quota

def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some used, some request, some limit] =>
    IO.println (Quota.dispatch used request limit)
    return 0
  | _ =>
    IO.eprintln "usage: quota USED REQUEST LIMIT"
    return 2
