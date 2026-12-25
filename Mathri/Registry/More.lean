/-
The families registered in modules of their own (`Mathri.Registry.<Func>`), which `Mathri.Registry`
puts before those it lists itself.
-/
module

public import Mathri.Registry.Base

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.<Func>`. -/
def more : List Entries := []

end Mathri.Registry
