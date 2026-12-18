-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRegularLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarBilinearHasSum

/-! # Signed scalar production at shell zero -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart}

/-- At shell zero the predecessor coefficients are the literal endpoints
on every cutoff. A finite one-sided vacuum mass suffices for convergence
and for the signed production color sum on either chart. -/
theorem Item5PrimitivePrefix.tendsto_scalar_zero_and_hasSum_of_cutoffMass
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (e : PosWord) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ K) :
    Tendsto (fun F : Item5Cutoff => B.centeredScalar F.1 0 e) Item5Cutoff.exhaustion
        (𝓝 (connectedScalar (B.paired 0) (B.sourcePrepared 0) (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient (B.paired 0) (B.sourcePrepared 0) e)
        (connectedScalar (B.paired 0) (B.sourcePrepared 0) (e.1 :: e.2)) := by
  apply B.tendsto_scalar_and_hasSum_of_cutoffMass_and_colorLimits hValid 0 e hK hmass
  intro d
  exact B.tendsto_vacuumColor_of_cutoffMass_of_regular hValid 0 e d (Or.inr (Or.inl rfl))
    hK hmass (fun _ _ _ => tendsto_const_nhds) (fun _ _ _ _ => tendsto_const_nhds)

namespace Item5Observation

/-- At a positive ordered word, the initial chronological scalar series
has the difference of the actual production values once the finite
scalar sector and the two one-sided vacuum cutoff masses are bounded.
The initial color summation requires no assumption of predecessor convergence. -/
theorem hasSum_scalar_zero_of_finiteMass
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (m : ℕ) (p : Fin (m + 1) → CoefficientRgEdge)
    (κ b : ℝ) (hb : 0 < b) {C KX KY : ENNReal} (hC : C < ⊤)
    (hKX : KX < ⊤) (hKY : KY < ⊤) :
    let e : PosWord := (p 0, List.ofFn (p ∘ Fin.succ))
    (∀ F : Item5Cutoff, jointSectorMass (finiteMassKernel X Y F.1 F.2 hValid 0 0)
      κ b (infraredScale D.shell 1) 0 m ≤ C) →
    (∀ F : Item5Cutoff, (X.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ KX) →
    (∀ F : Item5Cutoff, (Y.addressVacuumRows 0 e).cutoffMass F (fun _ _ _ => 1) ≤ KY) →
    let o := Item5Observation.scalar e
    let A := addressChronological X Y 0 o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y 0 o - production X 0 o) := by
  intro e hmass hX hY o A
  exact hasSum_scalar_of_finiteMass_and_sideLimits X Y hValid 0 m p κ b hb hC hmass
    (X.tendsto_scalar_zero_and_hasSum_of_cutoffMass hValid e hKX hX).1
    (Y.tendsto_scalar_zero_and_hasSum_of_cutoffMass hValid e hKY hY).1

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
