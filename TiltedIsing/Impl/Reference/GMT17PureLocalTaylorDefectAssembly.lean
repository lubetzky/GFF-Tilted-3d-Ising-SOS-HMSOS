-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartMajorant
import Mathlib.Tactic

/-! # Assembly of one-step Taylor activity defects -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The activity of a total defect is controlled by the response defect and
    the shell-replacement defect on the same grid. -/
theorem taylorJetDiameterPhysicalActivity_sub_le_of_intermediate
    (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (X Y Z : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXY : taylorJetDiameterPhysicalActivity L N k κ ρ (X - Y) g ≤ ENNReal.ofReal a)
    (hYZ : taylorJetDiameterPhysicalActivity L N k κ ρ (Y - Z) g ≤ ENNReal.ofReal b) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (X - Z) g ≤ ENNReal.ofReal (a + b) := by
  have heq : X - Z = (X - Y) + (Y - Z) := by abel
  rw [heq]
  exact (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ _ _ g).trans
    ((add_le_add hXY hYZ).trans_eq (ENNReal.ofReal_add ha hb).symm)

end TiltedIsing.Impl.Reference.GMT20Parameters
