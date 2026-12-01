import Lean

namespace STLTableauxTest

/-- Project declarations used transitively by a declaration, including its proof. -/
partial def collectProjectDependencies (env : Lean.Environment)
    (name : Lean.Name) (seen : Lean.NameSet := {}) : Lean.NameSet := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  let publicName := (Lean.privateToUserName? name).getD name
  if !publicName.toString.startsWith "STLTableau." then return seen
  if let some info := env.find? name then
    let mut deps := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      deps := deps ++ value.getUsedConstants
    for dep in deps do
      seen := collectProjectDependencies env dep seen
  return seen

end STLTableauxTest
