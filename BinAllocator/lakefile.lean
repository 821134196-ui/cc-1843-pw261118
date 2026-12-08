import Lake
open Lake DSL

package BinAllocator where

@[default_target]
lean_lib BinAllocator

lean_exe bench where
  root := `Bench.Main

lean_exe memprobe where
  root := `Bench.MemProbe
