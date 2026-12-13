/-
Copyright (c) 2026 Geunyeol Yu. All rights reserved.
Released under the GNU General Public License, version 3. See LICENSE.
Authors: Geunyeol Yu
-/
import STLTableaux.Semantics.Signals

namespace STLTableau.Formula
variable {Var : Type*}

def untimedEventually (φ : Formula Var) : Formula Var := eventually (.unbounded 0) φ
def untimedAlways (φ : Formula Var) : Formula Var := always (.unbounded 0) φ

end STLTableau.Formula
