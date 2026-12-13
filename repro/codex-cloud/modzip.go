// Build with the x/mod sources from Factory's pinned Go SDK.
package main

import (
	"log"
	"os"

	"golang.org/x/mod/module"
	"golang.org/x/mod/zip"
)

func main() {
	if len(os.Args) != 6 {
		log.Fatal("usage: modzip module version checkout revision output.zip")
	}
	m := module.Version{Path: os.Args[1], Version: os.Args[2]}
	f, err := os.Create(os.Args[5])
	if err != nil {
		log.Fatal(err)
	}
	if err := zip.CreateFromVCS(f, m, os.Args[3], os.Args[4], ""); err != nil {
		log.Fatal(err)
	}
	if err := f.Close(); err != nil {
		log.Fatal(err)
	}
}
