-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedShell
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedReserve
import Mathlib.Tactic

/-! # The homogeneous remainder and its induced local forcing -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the fixed sampled chart prefix, evolve an
initial balanced irrelevant representative from any starting shell
while collecting its local
readout at each shell. Every subsequent contraction and ordinary
branch is included in this evolution. The exact readouts use the
nonzero cutoff at the outgoing scale. The remainder and its local
forcing decay in source-jet units with the common rate `7/12`. The
degree and activity reserves are chosen before the torus and input. -/
theorem witnessEndpoint_sampledInitialRemainderForcing_of_chartBounds :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (P : JetFlowConstants), P.κ / 2 ≤ c →
      let K := 1 + 64 * B * (128 / (P.κ / 2) ^ 2)
      let b := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2
      K * b ≤ 1 / 16 →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧
      ∀ {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
        (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
        (H lo : ℝ),
        LastModeSampledF54ShellBudget D g
          (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ))
          H lo P →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
        ∀ (start J : ℕ), lo ≤ (T.scale : ℝ) * infraredScale D.shell (start + J) →
        let Γ := torusFirstStepModePeriodLattice T
        let κ := P.κ / 2
        let ρ := P.ρ
        let Λ := P.c₁ / P.cΓ
        let s := infraredScale D.shell
        let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
        let t (j : ℕ) : ℂ := Real.sqrt (Zref j / Zref (j + 1))
        ∀ {m d : ℕ} (_hd : 0 < d)
          (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (anchor : Q[Γ]) (U : ℕ → FiniteVolumeJetChart Γ),
          (∀ j < J, WitnessGridChartBalanced (U (start + j)) ∧ Λ * ‖U (start + j)‖ / 2 ≤ r) →
          let I := FiniteVolumeBBFSiteWordIndex Γ d
          let good (a : I → ℂ) := ∀ i, a i ≠ 0 → InfraredBalancedLabels i.2.1 ∧
            ¬ witnessEndpointSampledIsQuadraticJet i
          ∀ a₀ : I → ℂ, good a₀ →
          let c₀ j := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s j) (U j) (d := d)
          let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
          let C j := Matrix.of fun i k => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site k)
          let out j r (a : I → ℂ) (i : I) :=
            witnessEndpointSampledRetainedCoefficients Γ (C j) idx idx (r := r) (c₀ j) a (t j) i
          let created j (a : I → ℂ) (i : I) :=
            witnessEndpointSampledSingletonContraction Γ (C j) idx idx (c₀ j) a (t j) i +
              ∑' r : ℕ, out j (r + 1) a i
          let active j := coefficientRgRetainedCutoffModes D j (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
          let ψ j (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeActiveModeProjection (active j) (finiteVolumeBBFGridField Γ grid α χ)
          let node j (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l =>
            ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ (ψ j) l.1.1 l.1.2 l.2))).prod
          let mass j (a : I → ℂ) := s j * ∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j)
            anchor (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖a i‖
          ∃ (a : ℕ → I → ℂ) (lift : ℕ → Q[Γ] → ℤ × ℤ),
            a 0 = a₀ ∧
            (∀ j ≤ J, good (a j) ∧ mass (start + j) (a j) ≤ (7 / 12 : ℝ) ^ j * mass start a₀) ∧
            ∀ j < J,
              (∀ p, (lift j p : Q[Γ]) = p) ∧
              (∀ p, ‖rgIntegerDisplacement (lift j p)‖ = finiteVolumeJetDistance Γ p) ∧
              let lifts (i : I) (l : Fin (i.1.val + 2)) :=
                lift j ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
              let jet := witnessEndpointSampledLocalJet Γ τ anchor lifts (created (start + j) (a j))
              (∑ i, (∑' r : ℕ, out (start + j) r (a j) i) • node (start + j + 1) i) =
                (∑ i, jet i • node (start + j + 1) i) + ∑ i, a (j + 1) i • node (start + j + 1) i ∧
              mass (start + j + 1) jet ≤ (1 / 16 : ℝ) * (7 / 12 : ℝ) ^ j * mass start a₀ := by
  obtain ⟨B, c, hB, hc, hShell⟩ := witnessEndpoint_sampledLocalizedIrrelevantShell_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro P hκc K b hres
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨r, hr, hr₃₂, hrate⟩ :=
    witnessEndpoint_sampledLocalizedContraction_of_reserve K b (zero_lt_one.trans_le hK) hres
  refine ⟨r, hr, hr₃₂, ?_⟩
  intro D g Zref hZref H lo hbudget T hT θ hθ start J hStop Γ κ ρ Λ s τ t
    m d hd site grid anchor U hU I good a₀ ha₀ c₀ idx C out created active ψ node mass
  choose lift hlift hdist hshell using fun j : Fin J =>
    hShell g Zref hZref H lo P hκc hbudget T hT θ hθ (start + J) hStop (start + j.val) (Nat.add_lt_add_left j.isLt start)
  have hx₀ (j : ℕ) : 0 ≤ Λ * ‖U j‖ / 2 := by dsimp only [Λ]; positivity [P.c₁_pos, P.cΓ_pos]
  let Good := {a : I → ℂ // good a}
  let bounds (j : Fin J) (a : Good) := hshell j hd site grid anchor (U (start + j)) (hU j j.isLt).1
    (((hU j j.isLt).2.trans hr₃₂).trans_lt (by norm_num)) a.val a.property
  let step (j : Fin J) (a : Good) : Good := ⟨(bounds j a).choose, (bounds j a).choose_spec.2.1⟩
  let f : ℕ → Good := Nat.rec ⟨a₀, ha₀⟩ fun j a => if hj : j < J then step ⟨j, hj⟩ a else a
  let lift' (j : ℕ) : Q[Γ] → ℤ × ℤ := if hj : j < J then lift ⟨j, hj⟩ else 0
  have hstep (j : ℕ) (hj : j < J) : f (j + 1) = step ⟨j, hj⟩ (f j) := by
    change (if h : j < J then step ⟨j, h⟩ (f j) else f j) = _
    rw [dite_eq_left hj]
  have hnonneg (j : ℕ) (a : I → ℂ) : 0 ≤ mass j a := by
    unfold mass witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    positivity
  have hsize (j : ℕ) (hj : j < J) : mass (start + j + 1) (f (j + 1)).val ≤ (7 / 12 : ℝ) * mass (start + j) (f j).val := by
    rw [hstep j hj]
    have hb := (bounds ⟨j, hj⟩ (f j)).choose_spec.2.2.1
    let x := Λ * ‖U (start + j)‖ / 2
    have hcoeff : (25 / 48 : ℝ) + K * (b + 2 * x / (1 - x)) / 2 ≤ 7 / 12 :=
      hrate x (hx₀ (start + j)) (hU j hj).2
    exact hb.trans (mul_le_mul_of_nonneg_right hcoeff (hnonneg (start + j) (f j).val))
  have hmass (j : ℕ) (hj : j ≤ J) : mass (start + j) (f j).val ≤ (7 / 12 : ℝ) ^ j * mass start a₀ := by
    induction j with
    | zero => simp only [f, Nat.rec_zero, Nat.add_zero, pow_zero, one_mul, le_refl]
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      calc
        _ ≤ (7 / 12 : ℝ) * mass (start + j) (f j).val := hsize j hj'
        _ ≤ (7 / 12 : ℝ) * ((7 / 12 : ℝ) ^ j * mass start a₀) :=
          mul_le_mul_of_nonneg_left (ih hj'.le) (by norm_num)
        _ = _ := by rw [pow_succ']; ring
  refine ⟨fun j => (f j).val, lift', rfl, fun j hj => ⟨(f j).property, hmass j hj⟩, ?_⟩
  intro j hj
  simp only [lift', dite_eq_left hj, hstep j hj]
  refine ⟨hlift ⟨j, hj⟩, hdist ⟨j, hj⟩, ?_⟩
  let jet := witnessEndpointSampledLocalJet Γ τ anchor (fun (i : I) l =>
    lift ⟨j, hj⟩ ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor))
      (created (start + j) (f j).val)
  have h := (bounds ⟨j, hj⟩ (f j)).choose_spec
  refine ⟨h.1, ?_⟩
  change mass (start + j + 1) jet ≤ _
  let x := Λ * ‖U (start + j)‖ / 2
  let cost := b + 2 * x / (1 - x)
  have hcost : 0 ≤ cost := by
    have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      exact zero_le_one.trans h
    have hx₁ : x < 1 := ((hU j hj).2.trans hr₃₂).trans_lt (by norm_num)
    exact add_nonneg (by dsimp only [b]; positivity) (div_nonneg
      (mul_nonneg (by norm_num) (hx₀ (start + j))) (sub_nonneg.mpr hx₁.le))
  have hsix : cost / 2 ≤ 1 / 16 := by
    have hc' : cost ≤ K * cost := by
      exact (one_mul cost).symm.le.trans (mul_le_mul_of_nonneg_right hK hcost)
    have hd' := hrate x (hx₀ (start + j)) (hU j hj).2
    change (25 / 48 : ℝ) + K * cost / 2 ≤ 7 / 12 at hd'
    linarith
  calc
    _ ≤ (cost / 2) * mass (start + j) (f j).val := h.2.2.2
    _ ≤ (1 / 16 : ℝ) * mass (start + j) (f j).val := mul_le_mul_of_nonneg_right hsix (hnonneg (start + j) _)
    _ ≤ (1 / 16 : ℝ) * ((7 / 12 : ℝ) ^ j * mass start a₀) :=
      mul_le_mul_of_nonneg_left (hmass j hj.le) (by norm_num)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
