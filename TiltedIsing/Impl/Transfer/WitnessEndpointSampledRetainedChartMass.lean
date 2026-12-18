-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass
import Mathlib.Tactic

/-! # Marked branching from the sampled ordinary chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- For a positive branching order on the sampled chart the outgoing
anchored mass is bounded by the product of the norm of the actual ordinary
chart and the anchored norm of the distinguished row (the proof of Lemma 5.47 [`lem:one-insertion-rg`]).
The order with no ordinary vertices is treated separately. -/
theorem witnessEndpoint_sampledRetainedCountedMass_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m n : ℕ} (hr : 0 < r)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledMarkedColourMass Γ mark κ ρ s anchor z
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r : ℝ)) * Λ ^ r *
        (1 / 2 : ℝ) ^ (r + 1)) *
      ((r + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r) := by
  intro J hline hJ hA hB c idx C W M
  let N (root i : Fin (r + 1)) (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :=
    if i = root then witnessEndpointSampledMarkedColourMass Γ mark κ ρ s anchor ⟨j, b⟩
    else finiteVolumeJetChartColorMass Γ U j.val b
  have hmark (z : WitnessEndpointSampledWordColour d) :
      0 ≤ witnessEndpointSampledMarkedColourMass Γ mark κ ρ s anchor z := by
    unfold witnessEndpointSampledMarkedColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (norm_nonneg _)
  have hord (j : Fin (2 * d)) (b : Fin (j.val + 2) → Bool) :
      0 ≤ finiteVolumeJetChartColorMass Γ U j.val b := by
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ite_nonneg (norm_nonneg _) le_rfl
  have hN root i j b : 0 ≤ N root i j b := ite_nonneg (hmark _) (hord _ _)
  have h := witnessEndpoint_sampledRetainedCountedMass_le_of_spatialBounds Γ hr τ g site
    c mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor N hN A B (n := n) ?_
  · refine h.trans ?_
    rw [mul_assoc (ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r : ℝ)) * Λ ^ r *
      (1 / 2 : ℝ) ^ (r + 1))) ((r + 1 : ℕ) : ℝ≥0∞)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hM (root : Fin (r + 1)) :
        (∑ j, ∑ b, ENNReal.ofReal (N root root j b)) = ENNReal.ofReal M := by
      unfold M N
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hmark _)]
      simp only [ite_true, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hmark _)]
    have hOrd (root i : Fin (r + 1)) (hi : i ≠ root) :
        (∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤ ENNReal.ofReal ‖U‖ := by
      have hOrd := ENNReal.ofReal_le_ofReal (witnessEndpoint_sampledOrdinaryColourMass_total_le Γ U d)
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => hord _ _)] at hOrd
      simpa only [N, ite_eq_right hi, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hord _ _)] using hOrd
    have hroot (root : Fin (r + 1)) :
        (∏ i, ∑ j, ∑ b, ENNReal.ofReal (N root i j b)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal ‖U‖) ^ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), hM]
      apply mul_le_mul_of_nonneg_left _ zero_le
      calc
        _ ≤ ∏ _ ∈ Finset.univ.erase root, ENNReal.ofReal ‖U‖ :=
          Finset.prod_le_prod fun i hi => hOrd root i (Finset.ne_of_mem_erase hi)
        _ = _ := by simp
    exact (Finset.sum_le_sum fun root _ => hroot root).trans_eq (by simp [nsmul_eq_mul])
  · intro root f e S b f' slot role hb σ a hlen pivot K
    refine ⟨hline, hJ, hA, hB, ?_, ?_, ?_⟩
    · intro i hi α x u
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).1 α x u
      simpa only [K, c, ite_eq_right hi] using congrArg norm h
    · intro i hi
      have h := (witnessEndpoint_sampledOrdinaryRow_pinned_mass Γ τ hτ κ ρ s hρ hs U
        (f i) (hlen i) (b.val i) (b.property.2.2 i)).2
      simpa only [K, c, pivot, N, ite_eq_right hi] using h.le
    · have h := sampledMarkedColourMass_transport Γ mark κ ρ s anchor
        ⟨f root, b.val root⟩ (hlen root)
      simpa only [K, pivot, N, ite_true] using h.le

private theorem weightedSampledCoefficient_tsum_le {I : Type*} [Fintype I]
    (F : ℕ → I → ℂ) (W : I → ℝ) (hW : ∀ i, 0 < W i)
    (hfinite : (∑' r : ℕ, ENNReal.ofReal (∑ i, W i * ‖F r i‖)) ≠ ⊤) :
    (∀ i, Summable (fun r => ‖F r i‖)) ∧
      ENNReal.ofReal (∑ i, W i * ‖∑' r, F r i‖) ≤
        ∑' r : ℕ, ENNReal.ofReal (∑ i, W i * ‖F r i‖) := by
  let w (i : I) := ENNReal.ofReal (W i)
  have hsplit :
      (∑' r : ℕ, ENNReal.ofReal (∑ i, W i * ‖F r i‖)) =
        ∑ i, w i * ∑' r : ℕ, ENNReal.ofReal ‖F r i‖ := by
    simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hW i).le (norm_nonneg _)),
      ENNReal.ofReal_mul (hW _).le, ← ENNReal.tsum_mul_left]
    simpa only [w, tsum_fintype] using
      (ENNReal.tsum_comm (f := fun (r : ℕ) (i : I) => w i * ENNReal.ofReal ‖F r i‖))
  have hnorm (i : I) : (∑' r : ℕ, ENNReal.ofReal ‖F r i‖) ≠ ⊤ := by
    intro htop
    have hle := Finset.single_le_sum (f := fun i => w i * ∑' r : ℕ, ENNReal.ofReal ‖F r i‖)
      (fun i _ => zero_le) (Finset.mem_univ i)
    have hw : w i ≠ 0 := (ENNReal.ofReal_pos.mpr (hW i)).ne'
    rw [htop, ENNReal.mul_top hw, ← hsplit] at hle
    exact hfinite (top_le_iff.mp hle)
  have hsum (i : I) : Summable (fun r => ‖F r i‖) :=
    (ENNReal.summable_toReal (hnorm i)).congr (fun _ => ENNReal.toReal_ofReal (norm_nonneg _))
  refine ⟨hsum, ?_⟩
  rw [hsplit, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hW i).le (norm_nonneg _))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_mul (hW i).le,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum i)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hsum i))) zero_le

/-- Sum the positive branching orders of the sampled endpoint on one
shell. The smallness condition is on the actual ordinary chart norm
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedSeries_le_of_chart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (U : FiniteVolumeJetChart Γ) (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + 4 * (Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ])
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let c := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ s U (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s / 2) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let M := ∑ z : WitnessEndpointSampledWordColour d,
      witnessEndpointSampledMarkedColourMass Γ mark κ ρ s anchor z
    let x := Λ * ‖U‖ / 2
    x < 1 →
    (∑' r : ℕ, ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r + 1) c mark t i‖)) ≤
      ENNReal.ofReal (2 * M * x / (1 - x)) ∧
    (∀ i : FiniteVolumeBBFSiteWordIndex Γ n, Summable (fun r : ℕ =>
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r + 1) c mark t i‖)) ∧
    ENNReal.ofReal (∑ i, W i *
      ‖∑' r : ℕ, witnessEndpointSampledRetainedCoefficients Γ C idx idx
        (r := r + 1) c mark t i‖) ≤ ENNReal.ofReal (2 * M * x / (1 - x)) ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (eval : FiniteVolumeBBFSiteWordIndex Γ n → E),
      let F (r : ℕ) i :=
        witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r + 1) c mark t i
      Summable (fun r : ℕ => ‖∑ i, F r i • eval i‖) ∧
      (∑' r : ℕ, ∑ i, F r i • eval i) = ∑ i, (∑' r : ℕ, F r i) • eval i := by
  intro J hline hJ hA hB c idx C W M x hx
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro z _
    unfold witnessEndpointSampledMarkedColourMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (norm_nonneg _)
  have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
  let F (r : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
    witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r + 1) c mark t i
  have hseries : (∑' r : ℕ, ENNReal.ofReal (∑ i, W i * ‖F r i‖)) ≤
      ENNReal.ofReal (2 * M * x / (1 - x)) := by
    calc
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (2 * M * x ^ (r + 1)) := by
        apply ENNReal.tsum_le_tsum
        intro r
        have h := witnessEndpoint_sampledRetainedCountedMass_le_of_chart Γ (by omega : 0 < r + 1)
          τ hτ g site U mark κ ρ s cGram Λ hκ hρ hs hc hΛ t hreserve anchor A B
          (n := n) hline hJ hA hB
        refine h.trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (norm_nonneg U),
          ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        let k := r + 1
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
        have hk₀ : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk
        change (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) ≤ 2 * M * x ^ k
        have heq : (4 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) * Λ ^ k *
          (1 / 2 : ℝ) ^ (k + 1)) * (k + 1 : ℕ) * (M * ‖U‖ ^ k) =
            2 * M * x ^ k / k := by
          rw [pow_succ (1 / 2 : ℝ)]
          dsimp only [x]
          rw [show Λ * ‖U‖ / 2 = Λ * ‖U‖ * (1 / 2) by ring, mul_pow, mul_pow]
          field_simp [hk₀.ne', show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          ring
        rw [heq, div_le_iff₀ hk₀]
        exact le_mul_of_one_le_right (by positivity) hk
      _ = _ := by
        have hsum : Summable (fun r : ℕ => x ^ r) := summable_geometric_of_lt_one hx₀ hx
        have hsum' : Summable (fun r : ℕ => 2 * M * x ^ (r + 1)) := by
          simp only [pow_succ']
          exact (hsum.mul_left x).mul_left (2 * M)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum']
        apply congrArg ENNReal.ofReal
        simp only [pow_succ', ← mul_assoc, tsum_mul_left]
        rw [tsum_geometric_of_lt_one hx₀ hx, div_eq_mul_inv]
  have hW (i : FiniteVolumeBBFSiteWordIndex Γ n) : 0 < W i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight
    refine mul_pos (mul_pos (inv_pos.mpr (pow_pos (half_pos hs) 2)) (Real.exp_pos _)) ?_
    rw [norm_mul, norm_prod]
    apply mul_pos
    · rw [norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ ρ * Real.sqrt (s / 2))]
      exact pow_pos (mul_pos hρ (Real.sqrt_pos.mpr (half_pos hs))) _
    · exact Finset.prod_pos fun _ _ => by
        rw [norm_pow, Complex.norm_of_nonneg (half_pos hs).le]
        exact pow_pos (half_pos hs) _
  have hf := weightedSampledCoefficient_tsum_le F W hW
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hseries)
  refine ⟨hseries, hf.1, hf.2.trans hseries, ?_⟩
  intro E _ _ eval G
  change Summable (fun r : ℕ => ‖∑ i, F r i • eval i‖) ∧
    (∑' r : ℕ, ∑ i, F r i • eval i) = ∑ i, (∑' r : ℕ, F r i) • eval i
  have hsum i : Summable (fun r : ℕ => F r i • eval i) :=
    ((hf.1 i).of_norm).smul_const (eval i)
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => norm_sum_le _ _)
    exact summable_sum fun i _ =>
      ((hf.1 i).mul_right ‖eval i‖).congr fun r => (norm_smul _ _).symm
  · rw [Summable.tsum_finsetSum (fun i _ => hsum i)]
    exact Finset.sum_congr rfl fun i _ => ((hf.1 i).of_norm).tsum_smul_const _

end TiltedIsing.Impl.Transfer
