-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMixedHalfScale
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearJetHalfScale
import Mathlib.Tactic

/-! # Half-scale representative of the full physical bilinear subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The anchored jet mass implies absolute positional summability for
each fixed output label and jet word at positive scale. -/
private theorem summable_row_of_anchoredJetMass
    {n : ℕ} {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (K : SourceRGRawKernel)
    (α : Fin n → JetLeg)
    (h : Summable fun u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖K n u.1 u.2‖) / (n.factorial : ℝ)) :
    Summable (fun x => ‖K n α x‖) := by
  let a : ℝ := (s ^ 2)⁻¹ * s ^ jetWordOrder α / (n.factorial : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let e (x : Fin n → ℤ × ℤ) := (α, x)
  have he : Function.Injective e := fun _ _ he => congrArg Prod.snd he
  have hs' := (h.comp_injective he).mul_left a⁻¹
  apply hs'.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hw : 1 ≤ jetPositionWeight κ s (Fin.cons 0 x) := by
    unfold jetPositionWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  change ‖K n α x‖ ≤ a⁻¹ * (sourceAnchoredAreaWeight κ s 0 x *
    (s ^ jetWordOrder α * ‖K n α x‖) / (n.factorial : ℝ))
  calc
    _ ≤ jetPositionWeight κ s (Fin.cons 0 x) * ‖K n α x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hw
    _ = _ := by
      rw [sourceAnchoredAreaWeight]
      have he : (s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons 0 x) *
          (s ^ jetWordOrder α * ‖K n α x‖) / (n.factorial : ℝ) =
          a * (jetPositionWeight κ s (Fin.cons 0 x) * ‖K n α x‖) := by
        dsimp only [a]
        ring
      rw [he, inv_mul_cancel_left₀ ha.ne']

private theorem summable_mul_of_bounded_norm {X : Type*} {U T : X → ℂ} {B : ℝ}
    (hU : Summable (fun x => ‖U x‖)) (hT : ∀ x, ‖T x‖ ≤ B) :
    Summable (fun x => U x * T x) := by
  have hMajorant : Summable (fun x => ‖U x‖ * B) := hU.mul_right B
  have hLe (x : X) : ‖U x * T x‖ ≤ ‖U x‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hT x) (norm_nonneg _)
  exact (hMajorant.of_nonneg_of_le (fun x => norm_nonneg (U x * T x)) hLe).of_norm

/-- A test on low fields is bounded on each positional row. -/
private theorem summable_lowTest_of_norm {n : ℕ} {Rφ : ℝ}
    (φ : JetLowFamily Rφ n) (α : Fin n → JetLeg) (U : (Fin n → ℤ × ℤ) → ℂ)
    (hU : Summable (fun x => ‖U x‖)) :
    Summable (fun x => U x * ∏ i, φ.jetValue i (α i) (x i)) := by
  let B := ∏ i, ∫ k, ‖((φ i (α i).1).jet (α i).2).density k‖
    ∂((φ i (α i).1).jet (α i).2).spectralMeasure
  apply summable_mul_of_bounded_norm (B := B) hU
  intro x
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => ((φ i (α i).1).jet (α i).2).norm_value_le _)

/-- Splitting a signed contraction and its representative preserves the
tested pairing when both positional sums converge absolutely. -/
private theorem tested_split_of_summable {A X : Type*} [Fintype A]
    (M K W T : A → X → ℂ) (c : ℂ)
    (hM : ∀ α, Summable (fun x => M α x * T α x))
    (hK : ∀ α, Summable (fun x => K α x * T α x))
    (hW : ∀ α, Summable (fun x => W α x * T α x))
    (hEq : c * (∑ α : A, ∑' x, M α x * T α x) =
      ∑ α : A, ∑' x, W α x * T α x) :
    (c * (∑ α : A, ∑' x, (M α x + K α x) * T α x) =
      ∑ α : A, ∑' x, (W α x + c * K α x) * T α x) ∧
      ∀ α, Summable (fun x => (W α x + c * K α x) * T α x) := by
  have hV (α : A) : Summable (fun x => c * (K α x * T α x)) := (hK α).mul_left c
  refine ⟨?_, fun α => ((hW α).add (hV α)).congr fun x => by rw [add_mul, mul_assoc]⟩
  simp only [add_mul, mul_assoc c]
  rw [Finset.sum_congr rfl (fun α _ => (hM α).tsum_add (hK α)),
    Finset.sum_congr rfl (fun α _ => (hW α).tsum_add (hV α)),
    Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, hEq]
  simp only [tsum_mul_left, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
private theorem physicalBilinear_split_with_mass_correction
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b : ℝ}
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hb : 0 ≤ b)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let n := d.external
    let F (J : (Fin (a.words root).length → JetLeg) →
        (Fin (a.words root).length → ℤ × ℤ) → ℂ) :=
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := n) a g.value
        (Function.update (sourceRGRawMaskedInput a d.mask U) root J)
    let J := Function.update U root (sourceRGRawSector
      (sourceRGRawBilinearJetCorrection d root order U))
    ∀ α x, F (sourceRGRawPhysicalBilinearWord d root order U) α x =
      F (sourceRGRawMixedBilinearWord d root order U) α x +
        sourceRGRawColorContraction g (r + 1) d J n α x := by
  intro a n F J α x
  let Q := sourceRGRawBilinearJetCorrection d root order U
  have hMask : sourceRGRawMaskedInput a d.mask J =
      Function.update (sourceRGRawMaskedInput a d.mask U) root Q := by
    funext i l y
    by_cases hi : i = root
    · subst i
      rw [Function.update_self]
      by_cases hm : d.mask root l
      · have hSector : sourceRGRawSector Q (a.words root).length l y = Q l y := by
          rw [sourceRGRawSector, dite_eq_left rfl]
        simpa only [sourceRGRawMaskedInput, hm, ite_true, J, Function.update_self] using hSector
      · have hZero : Q l y = 0 := by
          simp [Q, sourceRGRawBilinearJetCorrection, hm]
        simp only [sourceRGRawMaskedInput, hm, ite_false, hZero]
    · simp only [J, sourceRGRawMaskedInput, Function.update_of_ne hi]
  have hColor : sourceRGRawColorContraction g (r + 1) d J n α x = F Q α x := by
    change sourceRGRawSector (n := n) _ n α x = _
    rw [sourceRGRawSector, dite_eq_left rfl, hMask]
  rw [hColor]
  exact d.physicalBilinear_contraction_split_of_shellControl S hs₁ hb
    root order pivot U N hInputs α x

set_option backward.isDefEq.respectTransparency false in
private theorem mixedBilinear_summable_norm
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b : ℝ}
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hb : 0 ≤ b)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (α : Fin d.external → JetLeg) :
    Summable fun x => ‖jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (Function.update (sourceRGRawMaskedInput d.family d.mask U) root
        (sourceRGRawMixedBilinearWord d root order U)) α x‖ := by
  let rev := (Equiv.swap 0 1).trans order
  let P (e : Fin 2 ≃ Fin (d.family.words root).length) :=
    jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (sourceRGRawLocalizedBilinearInput d root e U)
  have hPos (e : Fin 2 ≃ Fin (d.family.words root).length) :=
    d.localizedBilinearPosition_summable_of_centeredInputs g S hs₁ root e U pivot hb hInputs α
  apply (((hPos order).2.add (hPos rev).2).norm).congr
  intro x
  rw [show _ = P order α x + P rev α x from
    sourceRGRawLocalizedBilinear_contraction_split_of_summable g d root order U α x
      (fun π => (hPos order).1 (α ∘ π) (x ∘ π))
      (fun π => (hPos rev).1 (α ∘ π) (x ∘ π))]

set_option backward.isDefEq.respectTransparency false in
/-- The physical subtracted bilinear has a representative on adapted low
fields with both the mixed position estimate and the positive-jet mass.
Each majorant includes the same ordinary endpoints, color datum and
branching factorial (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGPhysicalBilinear_halfScale_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ Csample κ₀ : ℝ, 0 < Csample ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) {κ c₁ cΓ C b ρ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
    let s := infraredScale D.shell j
    ∀ (_hs₁ : s ≤ 1),
    ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hκ : κ ≤ κ₀) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRL : R ≤ L * s) (hD : S.HasDisplacementBound R)
    {r : ℕ} (_hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (_hn : 2 ≤ d.external)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length),
    ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ),
    (∀ i, 0 ≤ N i) →
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    let a := d.family
    let q := d.pairs
    let n := d.external
    let _Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let contractedBound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    let sampledBound := count * ((cΓ * s) ^ (q - r) * (Csample * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
    let jetBound := count * ((Real.sqrt (cΓ * s)) ^ (2 * (q - r)) *
      (∏ i, N i) * (c₁ * s) ^ r)
    let F := jetKernelOneStepAlternatingContraction a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawPhysicalBilinearWord d root order U))
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
         (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
           (s / 2) ^ jetWordOrder u.1 *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
       Summable out ∧
         (∑' u, out u) ≤ (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
           (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
           (2 * (contractedBound * N root + sampledBound * N root) + jetBound)) ∧
      ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ n), Rφ ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        (((r + 1).factorial : ℂ)⁻¹ *
          (∑ α : Fin n → JetLeg, ∑' x,
            F α x * ∏ i, φ.jetValue i (α i) (x i)) =
          ∑ α : Fin n → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
        ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i)) := by
  classical
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hMixed⟩ := sourceRGMixedBilinear_halfScale_of_rows D
  refine ⟨Csample, κ₀, hCsample, hκ₀, ?_⟩
  intro j κ c₁ cΓ C b ρ g s hs₁ S hC hb hρ hκ R L hR hL hRL hD r hr d root hn
    pivot order U N ζ hN hInputs a q n Z H Y g' hrow count contractedBound sampledBound jetBound F
  obtain ⟨W, hW, hTest⟩ := hMixed j hs₁ S hC hb hρ hκ hR hL hRL hD hr d root hn
    pivot order U N ζ hInputs hrow
  let J := Function.update U root (sourceRGRawSector
    (sourceRGRawBilinearJetCorrection d root order U))
  let K := sourceRGRawColorContraction g (r + 1) d J
  let c := ((r + 1).factorial : ℂ)⁻¹
  let V (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := c * K n α x
  refine ⟨W + V, ?_, ?_⟩
  · let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let w (u : X) := (ρ * Real.sqrt (s / 2)) ^ n *
      (4 * sourceAnchoredAreaWeight κ s 0 u.2) * (s / 2) ^ jetWordOrder u.1
    let m (P : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (u : X) :=
      w u * ‖sourceRGRawNormalize ζ (sourceRGRawSector P) n u.1 u.2‖ / (n.factorial : ℝ)
    let A := (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
      (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ)))
    have hW' : Summable (m W) ∧ (∑' u, m W u) ≤
        2 * A * (contractedBound * N root + sampledBound * N root) := by
      refine ⟨hW.1, hW.2.trans_eq ?_⟩
      dsimp only [A]
      ring
    have hV : Summable (m V) ∧ (∑' u, m V u) ≤ A * jetBound := by
      have h := d.bilinearJetCorrection_halfScale_le_of_shellControl
        S hb.le hρ root order pivot U N hN hInputs ζ
      have he (u : X) : m V u = w u *
          ‖sourceRGRawNormalize ζ K n u.1 u.2 * c‖ / (n.factorial : ℝ) := by
        have hv : sourceRGRawSector V n u.1 u.2 = V u.1 u.2 := by
          rw [sourceRGRawSector, dite_eq_left rfl]
        dsimp only [m, sourceRGRawNormalize]
        rw [hv]
        dsimp only [V]
        ac_rfl
      have h' : Summable (fun u : X =>
          w u * ‖sourceRGRawNormalize ζ K n u.1 u.2 * c‖ / (n.factorial : ℝ)) ∧
          (∑' u : X, w u * ‖sourceRGRawNormalize ζ K n u.1 u.2 * c‖ / (n.factorial : ℝ))
            ≤ A * jetBound := h
      have hm : m V = fun u =>
          w u * ‖sourceRGRawNormalize ζ K n u.1 u.2 * c‖ / (n.factorial : ℝ) := funext he
      rw [hm]
      exact h'
    have hn₀ (u : X) : 0 ≤ w u := by
      have hs := S.scale_pos.le
      unfold w sourceAnchoredAreaWeight jetPositionWeight
      positivity
    have hle (u : X) : m (W + V) u ≤ m W u + m V u := by
      have hv (P : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) :
          sourceRGRawSector P n u.1 u.2 = P u.1 u.2 := by
        rw [sourceRGRawSector, dite_eq_left rfl]
      simp only [m, sourceRGRawNormalize, hv, Pi.add_apply]
      rw [← add_div, ← mul_add, mul_add (ζ⁻¹ ^ (n / 2))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hn₀ u)) (by positivity)
    have hout := (hW'.1.add hV.1).of_nonneg_of_le (fun u =>
      div_nonneg (mul_nonneg (hn₀ u) (norm_nonneg _)) (by positivity)) hle
    refine ⟨hout, (hout.tsum_le_tsum hle (hW'.1.add hV.1)).trans ?_⟩
    rw [hW'.1.tsum_add hV.1]
    calc
      _ ≤ 2 * A * (contractedBound * N root + sampledBound * N root) + A * jetBound :=
        add_le_add hW'.2 hV.2
      _ = _ := by change _ = A * _; ring
  · intro Rφ φ hRφ hInv hSpect
    obtain ⟨hEq, hWsum⟩ := hTest φ hRφ hInv hSpect
    let M := jetKernelOneStepAlternatingContraction (q := q) (n := n) a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawMixedBilinearWord d root order U))
    have hSplit (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : F α x = M α x + K n α x :=
      physicalBilinear_split_with_mass_correction d root order pivot U N S hs₁ hb.le hInputs α x
    let T (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := ∏ i, φ.jetValue i (α i) (x i)
    have hKsum (α : Fin n → JetLeg) : Summable (fun x => K n α x * T α x) :=
      summable_lowTest_of_norm φ α _ (summable_row_of_anchoredJetMass S.kappa_nonneg S.scale_pos K α
        (d.bilinearJetCorrection_jetTotal_le_of_shellControl S hb.le root order pivot U N hN hInputs).1)
    have hMsum (α : Fin n → JetLeg) : Summable (fun x => M α x * T α x) :=
      summable_lowTest_of_norm φ α _ (mixedBilinear_summable_norm
        d root order pivot U N S hs₁ hb.le hInputs α)
    have h := tested_split_of_summable M (K n) W T c hMsum hKsum hWsum hEq
    change (c * (∑ α : Fin n → JetLeg, ∑' x, F α x * T α x) =
      ∑ α : Fin n → JetLeg, ∑' x, (W α x + c * K n α x) * T α x) ∧
      ∀ α, Summable (fun x => (W α x + c * K n α x) * T α x)
    simp_rw [hSplit]
    exact h

end TiltedIsing.Impl.RG
