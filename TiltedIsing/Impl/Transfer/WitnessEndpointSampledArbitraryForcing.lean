-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedShell
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledForcingPrefix
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledOutgoingMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledOutgoingSplit
import Mathlib.Tactic

/-! # Initial jet and subsequent forcing of an arbitrary sampled insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessForcingRate_le (j : ℕ) :
    (7 / 12 : ℝ) ^ j ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  let r := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hfour : r ^ (4 : ℕ) = (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [r, show -(3 / 4 : ℝ) * 4 = -3 by norm_num]
  have h : (7 / 12 : ℝ) ≤ r :=
    (pow_le_pow_iff_left₀ (by norm_num) hr.le (by decide : (4 : ℕ) ≠ 0)).mp
      (by rw [hfour]; norm_num)
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) h j

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A balanced initial insertion on the actual
sampled shell series has an outgoing local jet of size at most a common
constant times its input mass. The complementary outgoing
representative evolves under the same signed sampled shells and forces
the local jet at rate (2^{-3j/4}). This evolution includes every
contraction and ordinary branch of that complementary input. All norms
are in source-jet units. The reserves and bound precede the sampled
member, torus, twist, starting shell and arbitrary balanced input. -/
theorem witnessEndpoint_sampledArbitraryForcing_of_chartBounds :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (P : JetFlowConstants), P.κ / 2 ≤ c →
      let K := 1 + 64 * B * (128 / (P.κ / 2) ^ 2)
      let b := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2
      K * b ≤ 1 / 16 →
      ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
      ∀ {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
        (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
        (H lo : ℝ),
        LastModeSampledF54ShellBudget D g
          (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ))
          H lo P →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
        ∀ (k J : ℕ), lo ≤ (T.scale : ℝ) * infraredScale D.shell (k + 1 + J) →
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
          (∀ j ≤ J, WitnessGridChartBalanced (U (k + j)) ∧ Λ * ‖U (k + j)‖ / 2 ≤ r) →
          let I := FiniteVolumeBBFSiteWordIndex Γ d
          let good (a : I → ℂ) := ∀ i, a i ≠ 0 → InfraredBalancedLabels i.2.1 ∧
            ¬ witnessEndpointSampledIsQuadraticJet i
          ∀ a₀ : I → ℂ, (∀ i, a₀ i ≠ 0 → InfraredBalancedLabels i.2.1) →
          let c₀ j := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s j) (U j) (d := d)
          let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
          let G j := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
          let out j r (a : I → ℂ) (i : I) :=
            witnessEndpointSampledRetainedCoefficients Γ (G j) idx idx (r := r) (c₀ j) a (t j) i
          let created j (a : I → ℂ) (i : I) :=
            witnessEndpointSampledSingletonContraction Γ (G j) idx idx (c₀ j) a (t j) i +
              ∑' r : ℕ, out j (r + 1) a i
          let active j := coefficientRgRetainedCutoffModes D j (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
          let ψ j (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeActiveModeProjection (active j) (finiteVolumeBBFGridField Γ grid α χ)
          let node j (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l =>
            ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ (ψ j) l.1.1 l.1.2 l.2))).prod
          let mass j (a : I → ℂ) := s j * ∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j)
            anchor (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖a i‖
          ∃ (initialJet : I → ℂ) (a : ℕ → I → ℂ) (lift : ℕ → Q[Γ] → ℤ × ℤ),
            (∑ i, (∑' r : ℕ, out k r a₀ i) • node (k + 1) i) =
              (∑ i, initialJet i • node (k + 1) i) + ∑ i, a 0 i • node (k + 1) i ∧
            (∀ i, initialJet i ≠ 0 → InfraredBalancedLabels i.2.1 ∧
              witnessEndpointSampledIsQuadraticJet i ∧
                ∀ l, (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 = anchor) ∧
            mass (k + 1) initialJet ≤ C * mass k a₀ ∧
            (∀ j ≤ J, good (a j) ∧
              mass (k + 1 + j) (a j) ≤ C * mass k a₀ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
            ∀ j < J,
              (∀ p, (lift j p : Q[Γ]) = p) ∧
              (∀ p, ‖rgIntegerDisplacement (lift j p)‖ = finiteVolumeJetDistance Γ p) ∧
              let lifts (i : I) (l : Fin (i.1.val + 2)) :=
                lift j ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
              let jet := witnessEndpointSampledLocalJet Γ τ anchor lifts (created (k + 1 + j) (a j))
              (∑ i, (∑' r : ℕ, out (k + 1 + j) r (a j) i) • node (k + 1 + j + 1) i) =
                (∑ i, jet i • node (k + 1 + j + 1) i) + ∑ i, a (j + 1) i • node (k + 1 + j + 1) i ∧
              mass (k + 1 + j + 1) jet ≤
                (C / 16) * mass k a₀ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  obtain ⟨B₁, c₁, hB₁, hc₁, split⟩ := witnessEndpoint_sampledOutgoingSplit_le
  obtain ⟨B₂, c₂, hB₂, hc₂, forcing⟩ := witnessEndpoint_sampledInitialRemainderForcing_of_chartBounds
  refine ⟨max B₁ B₂, min c₁ c₂, hB₁.trans_le (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
  intro P hκ K b hbudgetDegree
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (by positivity)
  have hb : 0 ≤ b := by
    have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      exact zero_le_one.trans h
    dsimp only [b]
    positivity
  have hbudgetDegree₂ : (1 + 64 * B₂ * (128 / (P.κ / 2) ^ 2)) * b ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; gcongr; exact le_max_right _ _) hb).trans hbudgetDegree
  obtain ⟨r, hr, hr₃₂, force⟩ := forcing P (hκ.trans (min_le_right _ _)) hbudgetDegree₂
  let C := K * (7 / 6 : ℝ)
  refine ⟨r, C, hr, hr₃₂, by dsimp only [C]; positivity, ?_⟩
  intro D g Zref hZref H lo hbudget T hT θ hθ k J hStop Γ κ ρ Λ s τ t
    m d hd site grid anchor U hU I good a₀ ha₀ c₀ idx G out created active ψ node mass
  have hτ (w z) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hx : Λ * ‖U k‖ / 2 ≤ r := by simpa only [Nat.add_zero] using (hU 0 (Nat.zero_le J)).2
  have hx₃₂ := hx.trans hr₃₂
  have hcost : b + 2 * (Λ * ‖U k‖ / 2) / (1 - Λ * ‖U k‖ / 2) ≤ 1 / 4 := by
    have hb' := ((one_mul b).symm.le.trans (mul_le_mul_of_nonneg_right hK hb)).trans hbudgetDegree
    have hbranch : 2 * (Λ * ‖U k‖ / 2) / (1 - Λ * ‖U k‖ / 2) ≤ 2 / 31 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  obtain ⟨next, hread, hbal, hnext⟩ :=
    witnessEndpoint_sampledOutgoingMass_le_of_shellBudget g Zref hZref H lo P hbudget T hT θ hθ
      k (k + 1 + J) (by omega) hStop site grid anchor (U k)
      (by simpa only [Nat.add_zero] using (hU 0 (Nat.zero_le J)).1)
      (hx₃₂.trans_lt (by norm_num)) hcost a₀ ha₀
  obtain ⟨l₀, _, _, splitAt⟩ := split κ (half_pos P.κ_pos)
    (hκ.trans (min_le_left _ _)) D k Γ τ hτ
  obtain ⟨rem, hsplit, hgood, hjetMass, hremMass⟩ :=
    splitAt hd grid anchor ρ (zero_le_one.trans P.rho_ge_one) next hbal
  let initialJet := witnessEndpointSampledLocalJet Γ τ anchor (fun (i : I) l =>
    l₀ ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)) next
  have hjetSupport (i : I) (hi : initialJet i ≠ 0) :
      InfraredBalancedLabels i.2.1 ∧ witnessEndpointSampledIsQuadraticJet i ∧
        ∀ l, (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 = anchor := by
    let lifts (i : I) (l : Fin (i.1.val + 2)) :=
      l₀ ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
    have hLaw := witnessEndpoint_sampledInitialJet_and_sub_mass_le Γ τ hτ anchor κ ρ
      (s (k + 1)) (half_pos P.κ_pos).le lifts next hbal
    refine ⟨hLaw.2.2.1 i hi, ?_, ?_⟩
    · by_contra hq
      exact hi (by simp only [initialJet, witnessEndpointSampledLocalJet, ite_eq_right hq])
    · by_contra hx
      exact hi (by
        simp only [initialJet, witnessEndpointSampledLocalJet, witnessEndpointSampledAnchorCoefficient]
        split_ifs <;> rfl)
  have hinput : 0 ≤ mass k a₀ := by
    have hs : 0 < s k := div_pos D.shell.dStar.property (by positivity)
    unfold mass
    refine mul_nonneg hs.le (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (norm_nonneg _))
    unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hbound : mass (k + 1) rem ≤ C * mass k a₀ := by
    have hK₁ : 0 ≤ 1 + 64 * B₁ * (128 / κ ^ 2) := by positivity
    calc
      _ ≤ (1 + 64 * B₁ * (128 / κ ^ 2)) * ((7 / 6 : ℝ) * mass k a₀) :=
        hremMass.trans (mul_le_mul_of_nonneg_left hnext hK₁)
      _ ≤ K * ((7 / 6 : ℝ) * mass k a₀) :=
        mul_le_mul_of_nonneg_right (by dsimp only [K, κ]; gcongr; exact le_max_left _ _) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hU' (j : ℕ) (hj : j < J) :
      WitnessGridChartBalanced (U (k + 1 + j)) ∧ Λ * ‖U (k + 1 + j)‖ / 2 ≤ r := by
    rw [Nat.add_right_comm k 1 j]
    exact hU (j + 1) (by omega)
  obtain ⟨a, lift, ha, hamm, hsteps⟩ :=
    force g Zref hZref H lo hbudget T hT θ hθ (k + 1) J hStop hd site grid anchor U hU' rem hgood
  refine ⟨initialJet, a, lift, hread.trans (by rw [ha]; exact hsplit), hjetSupport, ?_, ?_, ?_⟩
  · calc
      _ ≤ (7 / 6 : ℝ) * mass k a₀ := hjetMass.trans hnext
      _ ≤ K * ((7 / 6 : ℝ) * mass k a₀) :=
        (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hK (by positivity))
      _ = _ := by dsimp only [C]; ring
  · intro j hj
    refine ⟨(hamm j hj).1, (hamm j hj).2.trans ?_⟩
    calc
      _ ≤ (7 / 12 : ℝ) ^ j * (C * mass k a₀) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (witnessForcingRate_le j) (by positivity)
  · intro j hj
    obtain ⟨hproj, hdist, heq, hsize⟩ := hsteps j hj
    refine ⟨hproj, hdist, heq, hsize.trans ?_⟩
    calc
      (1 / 16 : ℝ) * (7 / 12 : ℝ) ^ j * mass (k + 1) rem
          ≤ ((1 / 16 : ℝ) * (7 / 12 : ℝ) ^ j) * (C * mass k a₀) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (1 / 16 : ℝ) * ((7 / 12 : ℝ) ^ j * (C * mass k a₀)) :=
        mul_assoc _ _ _
      _ ≤ (1 / 16 : ℝ) * ((2 : ℝ) ^ (-(3 / 4 : ℝ) * j) * (C * mass k a₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (witnessForcingRate_le j) (by positivity)) (by norm_num)
      _ = _ := by ring

end TiltedIsing.Impl.Transfer
