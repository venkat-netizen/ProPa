import Lake
open Lake DSL

package Functional

lean_lib Testing

@[default_target]
lean_lib Functional where
  precompileModules := true
