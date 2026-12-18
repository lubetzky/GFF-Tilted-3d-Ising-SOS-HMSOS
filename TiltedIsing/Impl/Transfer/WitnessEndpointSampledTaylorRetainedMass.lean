-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorFixedOperator
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorLocalJet
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSpatialReserve
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # The fixed-weight Taylor estimate in retained site-word units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledBilinearIndex_coordinates
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (p : Fin 2 → Q[Γ]) (i : Fin 2) :
    let j := witnessEndpointSampledBilinearIndex Γ hn α anchor p
    finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 i = ((α i, JetMultiIndex.zero), anchor + p i) := by
  exact congrFun ((finiteVolumeBBFSiteWordCoordinates Γ 0).apply_symm_apply
    (fun l => ((α l, JetMultiIndex.zero), anchor + p l))) i

private theorem sampledBilinearIndex_injective
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) :
    Function.Injective (witnessEndpointSampledBilinearIndex Γ hn α anchor) := by
  intro p p' h
  funext i
  let get (j : FiniteVolumeBBFSiteWordIndex Γ n) :=
    (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2
      (Fin.castLE (Nat.le_add_left 2 j.1.val) i)).2
  have hp : get (witnessEndpointSampledBilinearIndex Γ hn α anchor p) = anchor + p i :=
    congrArg Prod.snd (sampledBilinearIndex_coordinates Γ hn α anchor p i)
  have hp' : get (witnessEndpointSampledBilinearIndex Γ hn α anchor p') = anchor + p' i :=
    congrArg Prod.snd (sampledBilinearIndex_coordinates Γ hn α anchor p' i)
  exact add_left_cancel (hp.symm.trans ((congrArg get h).trans hp'))

private theorem sampledBilinearIndex_preSpatial_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (p : Fin 2 → Q[Γ]) (κ ρ s : ℝ)
    (hρ : 0 ≤ ρ) (hs : 0 < s) :
    let j := witnessEndpointSampledBilinearIndex Γ hn α anchor p
    witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor (j.1.val + 2)
      (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) =
      (ρ ^ 2 / (s / 2)) * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 p) := by
  intro j
  have hrow : finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 =
      fun i : Fin 2 => ((α i, JetMultiIndex.zero), anchor + p i) :=
    funext (sampledBilinearIndex_coordinates Γ hn α anchor p)
  have hx : (Fin.cons anchor (fun i => anchor + p i) : Fin 3 → Q[Γ]) =
      fun i => (Fin.cons 0 p : Fin 3 → Q[Γ]) i + anchor := by
    funext i
    exact Fin.cases (by simp) (fun l => by simp [add_comm]) i
  change witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor 2
    (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) = _
  rw [hrow]
  unfold witnessEndpointSampledRetainedPreSpatialWeight
  simp only [JetMultiIndex.order, JetMultiIndex.zero, Pi.zero_apply, Finset.sum_const_zero,
    pow_zero, Finset.prod_const_one, mul_one, norm_pow,
    Complex.norm_of_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _))]
  rw [hx, finiteVolumeJetBBFPositionWeight_translate, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

private theorem sampledBilinearIndex_preSpatialMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ} (hn : 0 < n)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (m : FiniteVolumeBBFSiteWordIndex Γ n → ℂ)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    let I := witnessEndpointSampledBilinearIndex Γ hn α anchor
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor (i.1.val + 2)
        (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    ENNReal.ofReal (ρ ^ 2 / (s / 2)) * (∑ p, ENNReal.ofReal
      (finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 p)) * ‖m (I p)‖ₑ) ≤
      ENNReal.ofReal (∑ i, W i * ‖m i‖) := by
  intro I W
  have hW (i) : 0 ≤ W i := by
    unfold W witnessEndpointSampledRetainedPreSpatialWeight finiteVolumeJetBBFPositionWeight
    positivity
  let f (i : FiniteVolumeBBFSiteWordIndex Γ n) := ENNReal.ofReal (W i * ‖m i‖)
  let e : (Fin 2 → Q[Γ]) ↪ FiniteVolumeBBFSiteWordIndex Γ n :=
    ⟨I, sampledBilinearIndex_injective Γ hn α anchor⟩
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hW i) (norm_nonneg _))]
  calc
    _ = ∑ p, f (e p) := by
      apply Finset.sum_congr rfl
      intro p _
      change _ = ENNReal.ofReal (W (I p) * ‖m (I p)‖)
      rw [ENNReal.ofReal_mul (hW (I p)), ofReal_norm, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      unfold W
      rw [sampledBilinearIndex_preSpatial_eq Γ hn α anchor p κ ρ s hρ hs]
    _ ≤ _ := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The active next-shell Taylor operator subtracts
the actual local jet of the retained coefficient. Each derivative row
in outgoing site-word units is bounded by the full retained mass with
predecessor spatial weight. The common sampler constants precede all
adapted charts, tori, twists and supported insertions. -/
theorem witnessEndpoint_sampledTaylorRetainedMass_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
        (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∃ lift : Q[Γ] → ℤ × ℤ,
        (∀ p, (lift p : Q[Γ]) = p) ∧
        (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
        ∀ (α : Fin 2 → Fin 4) (anchor : Q[Γ]) {d n : ℕ} (hn : 0 < n)
          (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d),
          let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
          (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D (k + 1)) →
          ∀ (m : FiniteVolumeBBFSiteWordIndex Γ n → ℂ) (ρ : ℝ), 0 ≤ ρ →
          let I := witnessEndpointSampledBilinearIndex Γ hn α anchor
          let z (p : Fin 2 → Q[Γ]) (i : Fin 2) := lift (p i)
          let lifts (j : FiniteVolumeBBFSiteWordIndex Γ n) (l : Fin (j.1.val + 2)) :=
            lift ((finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 l).2 - anchor)
          let row := @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
            D.shell (k + 1) Γ _ τ α z (m ∘ I)
          let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
            ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
              finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
          let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
          let s := infraredScale D.shell
          let W (j : ℕ) (p : Fin 2 → Q[Γ]) :=
            ENNReal.ofReal (finiteVolumeJetBBFPositionWeight Γ κ (s j) (Fin.cons 0 p))
          let mass := ∑ j, witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor
            (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) * ‖m j‖
          ((∑ p, m (I p) • word ν₀ p) -
              witnessEndpointSampledLocalJet Γ τ anchor lifts m (I 0) • word ν₀ 0 =
            ∑ i : Fin 2, ∑ a : Fin 2, ∑ p, row i a p •
              word (Function.update ν₀ i (JetMultiIndex.unit a)) p) ∧
          ∀ i a,
            ENNReal.ofReal (ρ ^ 2 / s (k + 1)) *
              (∑ p, (ENNReal.ofReal (s (k + 1)) * W (k + 1) p) * ‖row i a p‖ₑ) ≤
                ENNReal.ofReal (B * (128 / κ ^ 2)) * ENNReal.ofReal mass := by
  obtain ⟨B, c, hB, hc, hOp⟩ := witnessEndpoint_sampledTaylorFixedOperator
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k Γ _ τ hτ
  obtain ⟨lift, hlift, hdist, hOp⟩ := hOp κ hκ hκc D k Γ τ hτ
  refine ⟨lift, hlift, hdist, ?_⟩
  intro α anchor d n hn ψ q hψ m ρ hρ I z lifts row word ν₀ s W mass
  obtain ⟨he, hm⟩ := hOp α anchor ψ hψ (m ∘ I)
  constructor
  · rw [witnessEndpoint_sampledLocalJet_bilinearIndex Γ hn α anchor τ lift m]
    exact he
  · intro i a
    have h := sampledBilinearIndex_preSpatialMass_le Γ hn α anchor m κ ρ (s k) hρ
      (div_pos D.shell.dStar.property (by positivity))
    have hhalf : s (k + 1) = s k / 2 := infraredScale_succ D.shell k
    rw [← hhalf] at h
    let F := ENNReal.ofReal (ρ ^ 2 / s (k + 1))
    let A := ENNReal.ofReal (B * (128 / κ ^ 2))
    calc
      _ ≤ F * (A * ∑ p, W k p * ‖m (I p)‖ₑ) := mul_le_mul_right (hm i a) F
      _ = A * (F * ∑ p, W k p * ‖m (I p)‖ₑ) := by ac_rfl
      _ ≤ _ := mul_le_mul_right h A

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the sampled ordinary chart, apply the
next-shell Taylor operator to the signed retained series, including
the one-vertex term. The chart bound pays the first spatial moment
at the same exponent. The exact active remainder and the bound refer
to the same coefficients and the same sampled ordinary history.
The constants precede all charts, flat twists, anchors and insertions. -/
theorem witnessEndpoint_sampledTaylorRetainedMass_le_of_chart :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ c →
    ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
      (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
    ∃ lift : Q[Γ] → ℤ × ℤ,
      (∀ p, (lift p : Q[Γ]) = p) ∧
      (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
    ∀ {d m n : ℕ} (hn : 0 < n) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
      (g : Fin 2 → ℝ × ℝ → ℂ) (t : ℂ) (U : FiniteVolumeJetChart Γ)
      (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
      (ρ cGram Λ : ℝ), 0 < ρ → 0 < cGram → 0 ≤ Λ →
      ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1 →
    ∀ (α : Fin 2 → Fin 4) (anchor : Q[Γ]) {f : ℕ}
      (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace f),
    let s := infraredScale D.shell
    let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
    (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D (k + 1)) →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A B' : JetLeg × Q[Γ] → H),
    let J := finiteVolumeJetBBFUnitPairing Γ τ g (s k) (cGram * s k)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ (s k) x) ≤ Λ / (s k) ^ 2) →
    (∀ l m, J l m = ⟪A l, B' m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B' m‖ ≤ 1) →
    let x := Λ * ‖U‖ / 2
    x < 1 →
    let u := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s k) U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let coeff (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      ∑' r : ℕ, witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) u mark t i
    let I := witnessEndpointSampledBilinearIndex Γ hn α anchor
    let lifts (j : FiniteVolumeBBFSiteWordIndex Γ n) (l : Fin (j.1.val + 2)) :=
      lift ((finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2 l).2 - anchor)
    let row := @witnessEndpointSampledTaylorBilinearRows lastMode_commonF54SamplingKernel
      D.shell (k + 1) Γ _ τ α (fun p i => lift (p i)) (coeff ∘ I)
    let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
      ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
    let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
    let W (p : Fin 2 → Q[Γ]) :=
      ENNReal.ofReal (finiteVolumeJetBBFPositionWeight Γ κ (s (k + 1)) (Fin.cons 0 p))
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledRootClusterColourMass Γ mark κ ρ (s k) anchor z
    ((∑ p, coeff (I p) • word ν₀ p) -
        witnessEndpointSampledLocalJet Γ τ anchor lifts coeff (I 0) • word ν₀ 0 =
      ∑ i : Fin 2, ∑ a : Fin 2, ∑ p, row i a p •
        word (Function.update ν₀ i (JetMultiIndex.unit a)) p) ∧
    ∀ i a,
      ENNReal.ofReal (ρ ^ 2 / s (k + 1)) *
        (∑ p, (ENNReal.ofReal (s (k + 1)) * W p) * ‖row i a p‖ₑ) ≤
        ENNReal.ofReal (B * (128 / κ ^ 2)) *
          ENNReal.ofReal (4 * (‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ) ^ 2 * M +
            2 * M * x / (1 - x)) := by
  obtain ⟨B, c, hB, hc, hTaylor⟩ := witnessEndpoint_sampledTaylorRetainedMass_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k Γ _ τ hτ
  obtain ⟨lift, hproj, hdist, hTaylor⟩ := hTaylor κ hκ hκc D k Γ τ hτ
  refine ⟨lift, hproj, hdist, ?_⟩
  intro d m n hn site g t U mark ρ cGram Λ hρ hGram hΛ hreserve α anchor f ψ s q hψ H _ _ A B'
    J hline hpair hA hB' x hx u idx C coeff I lifts row word ν₀ W M
  have hs : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hExact, hMass⟩ := hTaylor α anchor hn ψ hψ coeff ρ hρ.le
  refine ⟨hExact, fun i a => (hMass i a).trans ?_⟩
  have hSeries :=
    (witnessEndpoint_sampledRootClusterSeries_preSpatial_le_of_chart Γ τ hτ g site U mark
      κ ρ (s k) cGram Λ hκ.le hρ hs hGram hΛ t hreserve anchor A B'
      (n := n) hline hpair hA hB' hx).2.2
  exact mul_le_mul_right hSeries _

end TiltedIsing.Impl.Transfer
