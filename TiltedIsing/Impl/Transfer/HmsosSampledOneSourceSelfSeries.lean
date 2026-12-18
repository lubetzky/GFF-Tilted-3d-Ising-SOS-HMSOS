-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNormalSelf
import Mathlib.Tactic

/-! # The counted single-child remainder on the source chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The rescaled self-contraction separates retained and contracted leg factors. -/
theorem sourceRGSelf_legFactor {s ρ cΓ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hΓ : 0 ≤ cΓ) (a : ℝ) {f c n q : ℕ}
    (hn : n = f - c) (hdegree : f + 2 = q + q + n) (hc : c ≤ f) :
    (a * (ρ * Real.sqrt s)) ^ n * (cΓ * s) ^ q =
      a ^ (f - c) * (Real.sqrt cΓ / ρ) ^ (c + 2) * (ρ * Real.sqrt s) ^ (f + 2) := by
  have he : c + 2 = q + q := by omega
  let x := ρ * Real.sqrt s
  let τ := Real.sqrt cΓ / ρ
  have hx : τ * x = Real.sqrt cΓ * Real.sqrt s := by
    dsimp only [τ, x]
    field_simp
  have hq : (τ * x) ^ (q + q) = (cΓ * s) ^ q := by
    rw [hx, ← two_mul q, pow_mul, mul_pow, Real.sq_sqrt hΓ, Real.sq_sqrt hs.le]
  change (a * x) ^ n * (cΓ * s) ^ q = a ^ (f - c) * τ ^ (c + 2) * x ^ (f + 2)
  rw [← hq, ← hn, he, hdegree, mul_pow (a), mul_pow τ, pow_add x]
  ring

/-- At a fixed positive even output degree, the full anchored jet mass
bounds the outgoing weighted remainder mass after field normalization
and scale halving (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRemainderMass_le_of_anchoredSectorMass
    {κ ρ s C : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (ζ : ℂ) (K : SourceRGRawKernel) (k : ℕ) {B : ℝ}
    (hsupport : ∀ (l : ℕ), l ≠ k → ∀ α x, K (2 * l + 2) α x = 0)
    (hhalf : ∀ i : SourceRGRawSourceIndex,
      let n := 2 * i.1 + 2
      let a := Real.sqrt (‖ζ⁻¹‖ / 2)
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i *
        ‖sourceRGRawNormalize ζ K n i.2.1 i.2.2‖ ≤
        (2 * s * C) * ((a * (ρ * Real.sqrt s)) ^ n *
          (sourceAnchoredAreaWeight κ s 0 i.2.2 *
            (s ^ jetWordOrder i.2.1 * ‖K n i.2.1 i.2.2‖) / (n.factorial : ℝ)))) :
    let X := (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → ℤ × ℤ)
    let V (u : X) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖K (2 * k + 2) u.1 u.2‖) / ((2 * k + 2).factorial : ℝ)
    let T (i : SourceRGRawSourceIndex) :=
      ‖(sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
        sourceRGRawNormalize ζ K (2 * i.1 + 2) i.2.1 i.2.2‖
    Summable V → (∑' u, V u) ≤ B →
    Summable T ∧ (∑' i, T i) ≤
      (2 * s * C) * ((Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ (2 * k + 2) * B) := by
  intro X V T hV hVB
  let v (u : X) : SourceRGRawSourceIndex := ⟨k, u⟩
  have hv : Function.Injective v := fun _ _ hh => (Sigma.mk.inj hh).2.eq
  let A := (2 * s * C) * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ (2 * k + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW u : T (v u) ≤ A * V u := by
    have hw : 0 ≤ sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) (v u) := by
      unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split <;> positivity
    simpa only [v, T, A, V, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
      mul_assoc] using hhalf (v u)
  have hWs : Summable (T ∘ v) :=
    (hV.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hW
  have hext : Function.extend v (T ∘ v) 0 = T := by
    funext ⟨l, u⟩
    by_cases hl : k = l
    · subst l
      exact hv.extend_apply _ _ u
    · have hout : ¬ ∃ w, v w = ⟨l, u⟩ := fun ⟨_, h⟩ => hl (congrArg Sigma.fst h)
      rw [Function.extend_apply' _ _ _ hout]
      simp only [T, sourceRGRawNormalize, hsupport l (Ne.symm hl), mul_zero, norm_zero, Pi.zero_apply]
  have ht := hWs.hasSum
  rw [← hasSum_extend_zero hv, hext] at ht
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  have hsum := hWs.tsum_le_tsum hW (hV.mul_left A)
  rw [tsum_mul_left] at hsum
  exact (hsum.trans (mul_le_mul_of_nonneg_left hVB hA)).trans_eq (by dsimp only [A]; ring)

private theorem sampledSelf_sectorMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ C : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (ζ : ℂ) (U : SourceRGRawKernel)
    (hhalf : ∀ (K : SourceRGRawKernel) (i : SourceRGRawSourceIndex),
      let n := 2 * i.1 + 2
      let a := Real.sqrt (‖ζ⁻¹‖ / 2)
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i *
        ‖sourceRGRawNormalize ζ K n i.2.1 i.2.2‖ ≤
        (2 * s * C) * ((a * (ρ * Real.sqrt s)) ^ n *
          (sourceAnchoredAreaWeight κ s 0 i.2.2 *
            (s ^ jetWordOrder i.2.1 * ‖K n i.2.1 i.2.2‖) / (n.factorial : ℝ))))
    (z : JetKernelOneStepCanonicalSelfIndex) {N : ℝ} (hN : 0 ≤ N) :
    let d := z.datum
    let M (y : Fin (d.family.words 0).length → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight κ s (Fin.cons 0 (fun f => (y f).2)) *
        ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun f => (y f).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => U) 0
            (fun f => (y f).1) (fun f => (y f).2)‖)
    let T (i : SourceRGRawSourceIndex) :=
      ‖(sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
        sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 d (fun _ => U))
          (2 * i.1 + 2) i.2.1 i.2.2‖
    Summable M → (∑' y, M y) ≤ N →
    Summable T ∧ (∑' i, T i) ≤
      (2 * s * C) * ((Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ d.external *
        ((cΓ * s) ^ d.pairs * N / ((z.1 + 2).factorial : ℝ))) := by
  intro d M T hM hNsum
  let K := sourceRGRawColorContraction g 1 d (fun _ => U)
  obtain ⟨hsum, hbound⟩ := z.anchoredJetMass_le_of_markedMass G U hN hM hNsum
  have hd₂ := d.nonconstant
  change 2 ≤ d.external at hd₂
  let k := d.external / 2 - 1
  have hdeg : d.external = 2 * k + 2 := by
    have he := Nat.two_mul_div_two_of_even d.external_even
    dsimp only [k]
    omega
  let V (n : ℕ) (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 u.2 *
      (s ^ jetWordOrder u.1 * ‖K n u.1 u.2‖) / (n.factorial : ℝ)
  have hrow (n : ℕ) (he : d.external = n) :
      Summable (V n) ∧ (∑' u, V n u) ≤
        (cΓ * s) ^ d.pairs * N / ((z.1 + 2).factorial : ℝ) := by
    subst n
    exact ⟨hsum, hbound⟩
  have hsupport l (hl : l ≠ k) (α : Fin (2 * l + 2) → JetLeg)
      (x : Fin (2 * l + 2) → ℤ × ℤ) : K (2 * l + 2) α x = 0 := by
    have hn : 2 * l + 2 ≠ d.external := by rw [hdeg]; omega
    exact dite_eq_right hn
  obtain ⟨hV, hVB⟩ := hrow _ hdeg
  obtain ⟨ht, hb⟩ := sourceRGRawRemainderMass_le_of_anchoredSectorMass G.scale_pos hρ hC ζ K k hsupport
    (hhalf K) hV hVB
  rw [← hdeg] at hb
  exact ⟨ht, hb⟩

/-- Sum a nonnegative single-child observable whose datum-wise majorant
has the half-scale leg factors. At each complete degree and retained
selection the color fibers partition the marked input mass. -/
theorem sourceRGSelf_sum_of_degreeMass
    {κ s ρ a τ A : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hA : 0 ≤ A) (hreserve : a + τ ≤ 4 / 5)
    (U : SourceRGRawKernel) (H : JetKernelOneStepCanonicalSelfIndex → ℝ)
    (hH₀ : ∀ z, 0 ≤ H z) :
    let F (f : ℕ) := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U
    let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y
    let N (z : JetKernelOneStepCanonicalSelfIndex) :=
      ∑' y, if jetKernelOneStepWordColorMask (z.2.2.2.val 0) (fun t => (y t).1)
        then F z.1 y else 0
    (∀ f, Summable (F f)) → Summable D →
    (∀ z, H z ≤ A * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
      (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z)) →
    Summable H ∧ (∑' z, H z) ≤ A * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, D f := by
  intro F D N hF hD hterm
  let B (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) :=
    JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - c.val) S
  have hF₀ (f : ℕ) (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) : 0 ≤ F f y := by
    simp only [F, sourceRGChildMassTerm, ite_true, jetPositionWeight]
    positivity
  have hpartition (f c S) :
      (∑ b : B f c S, N ⟨f, c, S, b⟩) ≤ ∑' y, F f y := by
    let mass (β : Fin (f + 2) → Bool) :=
      ∑' y, if jetKernelOneStepWordColorMask β (fun t => (y t).1) then F f y else 0
    let color (b : B f c S) := b.val 0
    have hinj : Function.Injective color := by
      intro b b' h
      apply Subtype.ext
      funext i
      rw [Fin.eq_zero i]
      exact h
    calc
      _ = ∑ b : B f c S, mass (color b) := rfl
      _ ≤ ∑ β, mass β :=
        Finset.sum_le_sum_of_injOn color (fun _ _ _ _ h => hinj h) (by simp)
          (fun _ _ => le_rfl) (fun β _ _ => tsum_nonneg fun _ => by split <;> simp [hF₀])
      _ = _ := (sourceRGWordColorMass_partition
        (fun (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) t => (y t).1) (F f) (hF₀ f) (hF f)).2
  have hfinite f :
      (∑ c : {c // c ∈ Finset.range (f + 1)},
        ∑ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
          ∑ b : B f c S, H ⟨f, c, S, b⟩) ≤
        (A * jetKernelOneStepSelfConstant * τ ^ 2) * D f := by
    have hsc : 0 ≤ s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) := by
      positivity [hs.le]
    have hD₀ : 0 ≤ D f := mul_nonneg hsc (tsum_nonneg (hF₀ f))
    let E (c : ℕ) := a ^ (f - c) * τ ^ (c + 2)
    have hE c : 0 ≤ E c := by dsimp only [E]; positivity
    have hc (c : {c // c ∈ Finset.range (f + 1)}) :
        (∑ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
          ∑ b : B f c S, H ⟨f, c, S, b⟩) ≤
          (A) * (((f + 2).choose (c.val + 2) : ℝ) * E c.val) * D f := by
      have hb (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) :
          (∑ b : B f c S, H ⟨f, c, S, b⟩) ≤ (A) * E c.val * D f := by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun b (_ : b ∈ Finset.univ) =>
          hterm (⟨f, c, S, b⟩ : JetKernelOneStepCanonicalSelfIndex))
        change (∑ b : B f c S, H ⟨f, c, S, b⟩) ≤ _ at h
        refine h.trans ?_
        simp only [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hE c.val))
        exact mul_le_mul_of_nonneg_left (hpartition f c S) hsc
      apply (Finset.sum_le_sum (fun S _ => hb S)).trans_eq
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card, Fin.prod_univ_one]
      have hc' : c.val ≤ f := by have := Finset.mem_range.mp c.property; omega
      rw [show (f + 2).choose (f - c.val) = (f + 2).choose (c.val + 2) by
        rw [← show f + 2 - (f - c.val) = c.val + 2 by omega]
        exact (Nat.choose_symm (by omega)).symm]
      ring
    apply (Finset.sum_le_sum (fun c _ => hc c)).trans
    calc
      _ = (A) *
          (∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) * E c) * D f := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_coe_sort (Finset.range (f + 1))
          (fun c => (A) * (((f + 2).choose (c + 2) : ℝ) * E c) * D f)
      _ ≤ _ := by
        rw [show (A * jetKernelOneStepSelfConstant * τ ^ 2) * D f =
          (A) * (jetKernelOneStepSelfConstant * τ ^ 2) * D f by ring]
        have hb : (∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) * E c) ≤
            jetKernelOneStepSelfConstant * τ ^ 2 := by
          simpa only [E, mul_assoc] using
            jetKernelOneStep_self_contraction_constant_bound f a τ ha hτ hreserve
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hD₀
  have hCs : 0 ≤ jetKernelOneStepSelfConstant :=
    (by positivity : (0 : ℝ) ≤ ((0 + 2 : ℕ).choose 2 : ℝ) * (4 / 5) ^ (0 : ℕ)) |>.trans
      (jetKernelOneStep_le_self_constant 0)
  let J := A * jetKernelOneStepSelfConstant * τ ^ 2
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hD₀ (f : ℕ) : 0 ≤ D f :=
    mul_nonneg (by positivity [hs.le]) (tsum_nonneg (hF₀ f))
  have hdom : (∑' z, ENNReal.ofReal (H z)) ≤ ENNReal.ofReal (J * ∑' f, D f) := by
    rw [jetPropagatorMarkSelf_reindex H hH₀]
    apply (ENNReal.tsum_le_tsum (fun f => ENNReal.ofReal_le_ofReal (hfinite f))).trans_eq
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun f => mul_nonneg hJ (hD₀ f))
      (hD.mul_left J) |>.symm.trans (congrArg ENNReal.ofReal tsum_mul_left)
  have hHs : Summable H := jetPropagatorMark_summable_of_mass_bound H _ hH₀ hdom
  refine ⟨hHs, ?_⟩
  have hn : 0 ≤ J * ∑' f, D f := mul_nonneg hJ (tsum_nonneg hD₀)
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rwa [ENNReal.ofReal_tsum_of_nonneg hH₀ hHs]

/-- The full signed self-contraction remainder series on the marked
coefficient chart. The degree and color sums act on the original
complete word before the half-scale norm is applied. The moment
constant is chosen before the shell, normalization, and marked
kernel (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfRemainderSeries_le_of_degreeMass
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      (ζ : ℂ) (U : SourceRGRawKernel),
      let a := Real.sqrt (‖ζ⁻¹‖ / 2)
      let τ := Real.sqrt cΓ / ρ
      let F (f : ℕ) := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U
      let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
        ∑' y, F f y
      let T (z : JetKernelOneStepCanonicalSelfIndex) (i : SourceRGRawSourceIndex) :=
        (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
          sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => U))
            (2 * i.1 + 2) i.2.1 i.2.2
      a + τ ≤ 4 / 5 → (∀ f, Summable (F f)) → Summable D →
      (∀ z, Summable (fun i => ‖T z i‖)) ∧
      Summable (fun z => ∑' i, ‖T z i‖) ∧
      (∑' z, ∑' i, ‖T z i‖) ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, D f := by
  obtain ⟨C, hC, hhalf⟩ := sourceRGRemainderWeight_normalize_half_le
    (κ := 0) (κa := κ) le_rfl (by simpa only [zero_add] using hκ)
  refine ⟨C, hC, ?_⟩
  intro p g s c₁ cΓ ρ G hρ ζ U a τ F D T hreserve hF hD
  let N (z : JetKernelOneStepCanonicalSelfIndex) :=
    ∑' y, if jetKernelOneStepWordColorMask (z.2.2.2.val 0) (fun t => (y t).1)
      then F z.1 y else 0
  have hF₀ (f : ℕ) (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) : 0 ≤ F f y := by
    simp only [F, sourceRGChildMassTerm, ite_true, jetPositionWeight]
    positivity
  have hN₀ z : 0 ≤ N z := tsum_nonneg fun y => by split <;> simp [hF₀]
  have hall (f : ℕ) (i : Fin 1) :
      Summable (sourceRGChildMassTerm (i = 0) (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U) := by
    rw [Fin.eq_zero i]
    simpa only [F, eq_self_iff_true] using hF f
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      Summable (fun i => ‖T z i‖) ∧
        (∑' i, ‖T z i‖) ≤
          (2 * s * C) * ((a * (ρ * Real.sqrt s)) ^ z.datum.external *
            ((cΓ * s) ^ z.datum.pairs * N z / ((z.1 + 2).factorial : ℝ))) := by
    rcases z with ⟨f, c, S, b⟩
    let z : JetKernelOneStepCanonicalSelfIndex := ⟨f, c, S, b⟩
    have hi := (sourceRGCenteredColorInputs_of_completeDegreeMass
      (fun _ : Fin 1 => f) (fun _ => f - c.val) S 0 (fun _ => ⟨0, by omega⟩)
      κ s 0 (fun _ => U) (fun i hi => (hi (Fin.eq_zero i)).elim) (hall f)).1 b
    obtain ⟨hmarked, hmass⟩ := hi.markedMass
    simp only [zero_mul, add_zero] at hmarked hmass
    have hb := sampledSelf_sectorMass G hρ hC.le ζ U
      (fun K i => by simpa only [zero_add] using hhalf hρ.le G.scale_pos ζ K i)
      z (hN₀ z)
    exact hb hmarked hmass
  let H (z : JetKernelOneStepCanonicalSelfIndex) := ∑' i, ‖T z i‖
  have hH₀ z : 0 ≤ H z := tsum_nonneg fun _ => norm_nonneg _
  have hterm (z : JetKernelOneStepCanonicalSelfIndex) :
      H z ≤ (2 * C) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z) := by
    have hdeg := z.datum.total_degree
    have hn := z.datum.external_eq
    simp only [Fin.sum_univ_one] at hdeg hn
    change z.1 + 2 = _ at hdeg
    change z.datum.external = z.1 - z.2.1.val at hn
    apply (hpoint z).2.trans_eq
    rw [show (a * (ρ * Real.sqrt s)) ^ z.datum.external * _ =
      ((a * (ρ * Real.sqrt s)) ^ z.datum.external * (cΓ * s) ^ z.datum.pairs) *
        N z / ((z.1 + 2).factorial : ℝ) by ring,
      sourceRGSelf_legFactor G.scale_pos hρ G.gram_pos.le a hn hdeg
        (by have := Finset.mem_range.mp z.2.1.property; omega)]
    dsimp only [τ]
    ring
  obtain ⟨hsum, hbound⟩ := sourceRGSelf_sum_of_degreeMass G.scale_pos hρ.le (Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) hρ.le) (by positivity : 0 ≤ 2 * C)
    hreserve U H hH₀ hF hD hterm
  exact ⟨fun z => (hpoint z).1, hsum, hbound⟩

/-- The zero-jet bilinear position sum costs `2 * s ^ 2 * ‖ζ⁻¹‖`
times the full anchored jet mass. This restriction applies to a
single-child or branching color datum (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGRaw_zeroJetMass_of_anchoredJetMass
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (K : SourceRGRawKernel)
    (ζ : ℂ) (w w' : Fin 2) {N : ℝ}
    (hK : Summable (fun u : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 u.2 * (s ^ jetWordOrder u.1 * ‖K 2 u.1 u.2‖) / 2))
    (hN : (∑' u : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ),
      sourceAnchoredAreaWeight κ s 0 u.2 * (s ^ jetWordOrder u.1 * ‖K 2 u.1 u.2‖) / 2) ≤ N) :
    let α : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    Summable (fun x => ‖ζ⁻¹ * K 2 α x‖) ∧
      (∑' x, ‖ζ⁻¹ * K 2 α x‖) ≤ (2 * s ^ 2 * ‖ζ⁻¹‖) * N := by
  intro α
  let X := Fin 2 → ℤ × ℤ
  let V (u : (Fin 2 → JetLeg) × X) :=
    sourceAnchoredAreaWeight κ s 0 u.2 * (s ^ jetWordOrder u.1 * ‖K 2 u.1 u.2‖) / 2
  let i (x : X) := (α, x)
  let A := 2 * s ^ 2 * ‖ζ⁻¹‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi : Function.Injective i := fun _ _ e => congrArg Prod.snd e
  have hV u : 0 ≤ V u := by
    unfold V sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hα : jetWordOrder α = 0 := by
    simp [α, jetWordOrder, Fin.sum_univ_two, JetMultiIndex.zero, JetMultiIndex.order]
  have hpoint (x : X) : ‖ζ⁻¹ * K 2 α x‖ ≤ A * V (i x) := by
    have hW : 1 ≤ jetPositionWeight κ s (Fin.cons 0 x) := by
      unfold jetPositionWeight
      exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    have he : A * V (i x) = jetPositionWeight κ s (Fin.cons 0 x) * ‖ζ⁻¹ * K 2 α x‖ := by
      dsimp only [A, V, i, sourceAnchoredAreaWeight]
      rw [hα, pow_zero, one_mul, norm_mul]
      field_simp
    rw [he]
    exact le_mul_of_one_le_left (norm_nonneg _) hW
  change Summable V at hK
  have hDom := (hK.comp_injective hi).mul_left A
  have hrow := hDom.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hrow, (hrow.tsum_le_tsum hpoint hDom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (((hK.comp_injective hi).tsum_le_tsum_of_inj i hi (fun u _ => hV u)
      (fun _ => le_rfl) hK).trans hN) hA

/-- Sum the signed zero-momentum self-contractions in any ordered
black-white flavor pair. The degree and color count is the same one
used for the positive-degree remainder. The coefficient readout costs
`4 / ρ ^ 2` in place of the half-scale remainder factor
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfLocalSeries_le_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ ρ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (U : SourceRGRawKernel) (w w' : Fin 2) :
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    let F (f : ℕ) := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U
    let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y
    let α : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    let T (z : JetKernelOneStepCanonicalSelfIndex) (x : Fin 2 → ℤ × ℤ) :=
      ζ⁻¹ * sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 α x
    a + τ ≤ 4 / 5 → (∀ f, Summable (F f)) → Summable D →
    (∀ z, Summable (fun x => ‖T z x‖)) ∧
      Summable (fun z => ∑' x, ‖T z x‖) ∧
      (∑' z, ∑' x, ‖T z x‖) ≤
        (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, D f := by
  intro a τ F D α T hreserve hF hD
  let N (z : JetKernelOneStepCanonicalSelfIndex) :=
    ∑' y, if jetKernelOneStepWordColorMask (z.2.2.2.val 0) (fun t => (y t).1)
      then F z.1 y else 0
  have hN₀ z : 0 ≤ N z := by
    apply tsum_nonneg
    intro y
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  let H (z : JetKernelOneStepCanonicalSelfIndex) := ∑' x, ‖T z x‖
  have hH₀ z : 0 ≤ H z := tsum_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ (4 / ρ ^ 2 : ℝ) := by positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hτ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      Summable (fun x => ‖T z x‖) ∧
      H z ≤ (4 / ρ ^ 2) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z) := by
    by_cases htwo : z.datum.external = 2
    · rcases z with ⟨f, c, S, b⟩
      let z : JetKernelOneStepCanonicalSelfIndex := ⟨f, c, S, b⟩
      have hall (i : Fin 1) :
          Summable (sourceRGChildMassTerm (i = 0) (⟨0, by omega⟩ : Fin (f + 2))
            κ s 0 U) := by
        rw [Fin.eq_zero i]
        simpa only [F, eq_self_iff_true] using hF f
      have hi := (sourceRGCenteredColorInputs_of_completeDegreeMass
        (fun _ : Fin 1 => f) (fun _ => f - c.val) S 0 (fun _ => ⟨0, by omega⟩)
        κ s 0 (fun _ => U) (fun i hi => (hi (Fin.eq_zero i)).elim) hall).1 b
      obtain ⟨hmarked, hmass⟩ := hi.markedMass
      simp only [zero_mul, add_zero] at hmarked hmass
      let K := sourceRGRawColorContraction g 1 z.datum (fun _ => U)
      let V (n : ℕ) (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 u.2 *
          (s ^ jetWordOrder u.1 * ‖K n u.1 u.2‖) / (n.factorial : ℝ)
      have hrow (n : ℕ) (he : z.datum.external = n) :
          Summable (V n) ∧ (∑' u, V n u) ≤
            (cΓ * s) ^ z.datum.pairs * N z / ((z.1 + 2).factorial : ℝ) := by
        subst n
        exact z.anchoredJetMass_le_of_markedMass G U (hN₀ z) hmarked hmass
      obtain ⟨hV, hVB⟩ := hrow 2 htwo
      simp only [V, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at hV hVB
      have hb := sourceRGRaw_zeroJetMass_of_anchoredJetMass G.kappa_nonneg G.scale_pos K ζ w w'
        hV hVB
      refine ⟨hb.1, hb.2.trans_eq ?_⟩
      have hdeg := z.datum.total_degree
      have hn := z.datum.external_eq
      simp only [Fin.sum_univ_one] at hdeg hn
      change z.1 + 2 = _ at hdeg
      change z.datum.external = z.1 - z.2.1.val at hn
      have he : z.2.1.val ≤ z.1 := by
        have := Finset.mem_range.mp z.2.1.property
        omega
      have hlegs := sourceRGSelf_legFactor G.scale_pos hρ G.gram_pos.le a hn hdeg he
      rw [htwo] at hlegs
      have hfactor : (4 / ρ ^ 2) * s * (a * (ρ * Real.sqrt s)) ^ 2 =
          2 * s ^ 2 * ‖ζ⁻¹‖ := by
        rw [mul_pow, mul_pow, show a ^ 2 = ‖ζ⁻¹‖ / 2 from Real.sq_sqrt (by positivity),
          Real.sq_sqrt G.scale_pos.le]
        field_simp
        ring
      change _ = (4 / ρ ^ 2) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z)
      rw [← hfactor, ← mul_assoc]
      calc
        _ = (4 / ρ ^ 2) * s *
          (((a * (ρ * Real.sqrt s)) ^ 2 * (cΓ * s) ^ z.datum.pairs) * N z /
            ((z.1 + 2).factorial : ℝ)) := by ring
        _ = _ := by
          rw [hlegs]
          dsimp only [τ]
          ring
    · have hz (x : Fin 2 → ℤ × ℤ) : T z x = 0 := by
        have hzero : sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 α x = 0 :=
          dite_eq_right (Ne.symm htwo)
        simp only [T, hzero, mul_zero]
      simp only [hz, norm_zero, summable_zero, H, tsum_zero, true_and]
      positivity [G.scale_pos.le, hN₀ z]
  obtain ⟨hs, hb⟩ := sourceRGSelf_sum_of_degreeMass G.scale_pos hρ.le ha hτ hA
    hreserve U H hH₀ hF hD (fun z => (hpoint z).2)
  exact ⟨fun z => (hpoint z).1, hs, hb⟩

end TiltedIsing.Impl.RG
