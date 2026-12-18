-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYConstruction
public import TiltedIsing.Impl.RG.NativeShellBridge
public import TiltedIsing.Impl.RG.RouteBNativeEndpointLaws

/-! # Structural admissibility facts for the native prescribed run -/

@[expose] public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped NNReal
local notation "Z" => ℤ × ℤ

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights} {d : ℝ}

/-- The symmetric Taylor coefficients give source symmetry for the
corrected initial endpoint of the prescribed native run. This proof uses the
corrected endpoint statement and does not use the separate positive-radius seed
bound. -/
theorem packet8NativeRunY_initialSourceLaws_of_P188
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    {r : ℝ≥0}
    (hP188 : P188.Corrected T ⟨a, ha⟩ ⟨c, hc⟩ ⟨K, hK⟩ r) :
    SourceLaw (packet8NativeRunY T).initial ∧
      KernelChart.sourceSymmetry (packet8NativeRunY T).initial := by
  change SourceLaw (fun e => T.correctedSource (e.1 :: e.2)) ∧
      KernelChart.sourceSymmetry (fun e => T.correctedSource (e.1 :: e.2))
  refine ⟨Packet8NativeTrajectoryAt.routeB_correctedSource_law T, ?_⟩
  intro m e π
  funext n
  funext α
  funext p
  have hTaylor := hP188.2.2.2.1 n α p
  have hcoeff := hTaylor.1 m e π
  have hf (v : Fin (m + 1) → CoefficientRgEdge) :
      List.ofFn v = v 0 :: List.ofFn (v ∘ Fin.succ) := List.ofFn_succ
  change T.correctedSource ((e ∘ π) 0 :: List.ofFn ((e ∘ π) ∘ Fin.succ)) n α p =
    T.correctedSource (e 0 :: List.ofFn (e ∘ Fin.succ)) n α p
  rw [← hf (e ∘ π), ← hf e]
  exact hcoeff

/-- Source covariance supplies the initial structural clauses of
admissibility for the prescribed native run. The quantitative endpoint and
all-depth clauses remain separate estimates. -/
theorem packet8NativeRunY_initialAdmissibilityLaws_of_P188_and_covariant
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    {r : ℝ≥0}
    (hP188 : P188.Corrected T ⟨a, ha⟩ ⟨c, hc⟩ ⟨K, hK⟩ r)
    (hCov : Packet3.PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource) :
    ((packet8NativeRunY T).history 0).2 = 0 ∧
      SourceLaw (packet8NativeRunY T).initial ∧
      KernelChart.sourceSymmetry (packet8NativeRunY T).initial ∧
      SourceTranslation (physicalKernelChart (movingNativeChart T.outer) false).p
        (packet8NativeRunY T).initial := by
  refine ⟨packet8NativeRunY_initialRatio T, ?_⟩
  obtain ⟨hLaw, hSym⟩ := packet8NativeRunY_initialSourceLaws_of_P188 T ha hc hK hP188
  refine ⟨hLaw, hSym, ?_⟩
  change SourceTranslation T.outer.shell.p
    (fun e => T.correctedSource (e.1 :: e.2))
  exact Packet8NativeTrajectoryAt.routeB_correctedSource_translation_of_covariant T hCov

/-- A finite positive-source endpoint mass for one connected output controls
every tested two-edge row, after multiplying by the bounded Fourier phase. -/
theorem packet8NativeRunY_testedPairSummable_of_connectedEndpointMass
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (i t : Fin 3)
    (p : ReferenceSamplingPlane) (v : ℂ)
    {κ b s ρ : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hρ : 0 < ρ)
    (hMass : item5EndpointMass ((packet8NativeRunY T).connectedOutput j) κ b s ρ < ⊤) :
    Summable (fun z : Z => ‖heightTestPhase p (-z) *
      (2 * (v * p180Item5Pair ((packet8NativeRunY T).connectedOutput j) ![i, t] z))‖) := by
  let U := (packet8NativeRunY T).connectedOutput j
  have hcoeff : ENNReal.ofReal (ρ ^ (1 + 1)) *
      jointSectorMass U κ b s 0 1 ≤ item5EndpointMass U κ b s ρ := by
    unfold item5EndpointMass
    calc
      _ ≤ ENNReal.ofReal (ρ ^ (1 + 1)) *
          (∑' n : ℕ, jointSectorMass U κ b s n 1) := by
        exact mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun n : ℕ =>
          jointSectorMass U κ b s n 1) 0)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ρ ^ (m + 1)) *
          (∑' n : ℕ, jointSectorMass U κ b s n m) :=
        ENNReal.le_tsum (f := fun m : ℕ => ENNReal.ofReal (ρ ^ (m + 1)) *
          (∑' n : ℕ, jointSectorMass U κ b s n m)) 1
  have hSector : jointSectorMass U κ b s 0 1 < ⊤ := by
    have hProduct : ENNReal.ofReal (ρ ^ 2) * jointSectorMass U κ b s 0 1 ≠ ⊤ :=
      ne_top_of_le_ne_top hMass.ne hcoeff
    by_contra htop
    have hρ0 : ENNReal.ofReal (ρ ^ 2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ 2))
    have htop' : jointSectorMass U κ b s 0 1 = ⊤ :=
      le_antisymm le_top (not_lt.mp htop)
    rw [htop'] at hProduct
    simp [hρ0] at hProduct
  have hcost := p180CountCost_le_of_item5 U (κ := κ) (b := b) hκ.le hs
  have hcost' : p180CountCost (κ / 2) s (fun _ : Unit => p180Item5Pair U) ≠ ⊤ :=
    ne_top_of_le_ne_top hSector.ne hcost
  obtain ⟨hJoint, _⟩ := p180Joint_of_countCost (a := κ / 2) (s := s)
    (by positivity : 0 < κ / 2) (fun _ : Unit => p180Item5Pair U) hcost'
  have hrow : Summable (fun z : Z => ‖p180Item5Pair U ![i, t] z‖) := by
    simpa [U] using (hJoint ![i, t]).prod_factor ()
  simpa only [norm_mul, norm_heightTestPhase, one_mul, mul_assoc] using
    hrow.mul_left ‖(2 * v : ℂ)‖

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
