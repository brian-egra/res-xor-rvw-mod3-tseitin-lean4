import Lake
open Lake DSL

package «res_xor_rvw_mod3_tseitin» where
  version := v!"1.0.0"

@[default_target]
lean_lib «ResXorRVWMod3Tseitin» where
  globs := #[.one `ResXorRVWMod3Tseitin]
