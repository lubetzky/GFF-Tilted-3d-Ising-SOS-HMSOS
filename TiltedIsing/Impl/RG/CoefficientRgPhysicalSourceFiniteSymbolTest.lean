-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase
import Mathlib.Tactic

/-! # Ordered symbol tests of finite exterior classes -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Filter
open scoped Topology
open scoped BigOperators

/-- An exterior coefficient at a word of distinct modes reads the full ordered
symbol. All orderings of the support give the same contribution because the
two permutation signs cancel. The chosen Fourier word weight is retained
(§5.4.1 [`sec:infrared-scales`]). -/
theorem jetFiniteModePolynomial_coord_eq_orderedSymbol
    {d n : ℕ} {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (α : Fin (2 * d) → Fin 4) (q : Fin (2 * d) → ℝ × ℝ) (weight : ℕ → ℂ)
    (f : Fin (n + 2) → Fin (2 * d)) (hf : Function.Injective f)
    (hn : n < 2 * d)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ f) (q ∘ f) i)) :
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let S := Finset.univ.image f
    let coord := (monomialBasis d).coord S
    let words := (Finset.univ : Finset (Fin (n + 2) → Fin (2 * d))).filter
      (fun a => Function.Injective a ∧ Finset.univ.image a = S)
    coord (jetFiniteModePolynomial α q b weight K) =
      (words.card : ℂ) * ((weight n * K.symbol (n + 1) (α ∘ f) (q ∘ f)) *
        coord (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ f))) := by
  classical
  intro b S coord words
  have hcard : S.card = n + 2 := by
    simp [S, Finset.card_image_of_injective _ hf]
  have hcoeff (k : ℕ) (a : Fin (k + 2) → Fin (2 * d))
      (ha : ¬ (Function.Injective a ∧ Finset.univ.image a = S)) :
      coord (ExteriorAlgebra.ιMulti ℂ (k + 2) (b ∘ a)) = 0 := by
    by_cases hai : Function.Injective a
    · have hne : S ≠ Finset.univ.image a := fun he => ha ⟨hai, he.symm⟩
      apply norm_le_zero_iff.mp
      simpa only [hne, ite_false] using firstTreeExternalBasisWord_coord_norm a S
    · rw [AlternatingMap.map_eq_zero_of_not_injective _ _ (fun h => hai h.of_comp), map_zero]
  have hdegree (k : ℕ) (hk : k ≠ n) (a : Fin (k + 2) → Fin (2 * d)) :
      coord (ExteriorAlgebra.ιMulti ℂ (k + 2) (b ∘ a)) = 0 := by
    apply hcoeff
    rintro ⟨ha, he⟩
    have h := Finset.card_image_of_injective Finset.univ ha
    rw [he, hcard, Finset.card_fin] at h
    omega
  have hperm (a : Fin (n + 2) → Fin (2 * d)) (ha : Function.Injective a)
      (he : Finset.univ.image a = S) : ∃ π : Equiv.Perm (Fin (n + 2)), a = f ∘ π := by
    have hr : Set.range a = Set.range f := by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, S] using
        congrArg (fun T : Finset (Fin (2 * d)) => (T : Set (Fin (2 * d)))) he
    let π := (Equiv.ofInjective a ha).trans
      ((Set.equivOfEq hr).trans (Equiv.ofInjective f hf).symm)
    refine ⟨π, funext fun i => ?_⟩
    have hi := congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply
      ((Set.equivOfEq hr) (Equiv.ofInjective a ha i)))
    exact hi.symm
  unfold jetFiniteModePolynomial
  simp only [map_sum]
  rw [Finset.sum_eq_single n]
  · calc
      _ = ∑ a ∈ words,
          coord (if InfraredReciprocalMomentum
            (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
            (weight n * K.symbol (n + 1) (α ∘ a) (q ∘ a)) •
              ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ a) else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ ha
        have hz := hcoeff n a (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        split_ifs <;> simp only [map_smul, hz, smul_zero, map_zero]
      _ = ∑ _a ∈ words, (weight n * K.symbol (n + 1) (α ∘ f) (q ∘ f)) *
            coord (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ f)) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨hai, he⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨π, rfl⟩ := hperm a hai he
        have hr : InfraredReciprocalMomentum
            (∑ i, infraredPhysicalMomenta p (α ∘ (f ∘ π)) (q ∘ (f ∘ π)) i) := by
          change InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ f) (q ∘ f) (π i))
          rwa [Equiv.sum_comp]
        rw [ite_eq_left hr]
        rw [jetPhysicalMomentum_sum] at hrec
        rw [show α ∘ (f ∘ π) = (α ∘ f) ∘ π from rfl,
          show q ∘ (f ∘ π) = (q ∘ f) ∘ π from rfl,
          K.symbol_permute _ _ _ hrec π]
        change coord ((_ : ℂ) • ExteriorAlgebra.ιMulti ℂ (n + 2) ((b ∘ f) ∘ π)) = _
        rw [AlternatingMap.map_perm]
        simp only [Units.smul_def, map_smul, smul_eq_mul]
        rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
      _ = _ := by simp [nsmul_eq_mul]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro a _
    have hz := hdegree k hk a
    split_ifs <;> simp only [map_smul, hz, smul_zero, map_zero]
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim

/-- Equality of one finite exterior coordinate identifies the ordered
symbol at the corresponding reciprocal tuple of distinct modes. -/
theorem jetFiniteModePolynomial_symbol_eq_of_coord_eq
    {d n : ℕ} {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (α : Fin (2 * d) → Fin 4) (q : Fin (2 * d) → ℝ × ℝ) (weight : ℕ → ℂ)
    (f : Fin (n + 2) → Fin (2 * d)) (hf : Function.Injective f)
    (hn : n < 2 * d) (hw : weight n ≠ 0)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ f) (q ∘ f) i))
    (h : let b := Pi.basisFun ℂ (Fin (2 * d))
         let coord := (monomialBasis d).coord (Finset.univ.image f)
         coord (jetFiniteModePolynomial α q b weight K) =
           coord (jetFiniteModePolynomial α q b weight L)) :
    K.symbol (n + 1) (α ∘ f) (q ∘ f) = L.symbol (n + 1) (α ∘ f) (q ∘ f) := by
  classical
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let S := Finset.univ.image f
  let coord := (monomialBasis d).coord S
  let words := (Finset.univ : Finset (Fin (n + 2) → Fin (2 * d))).filter
    (fun a => Function.Injective a ∧ Finset.univ.image a = S)
  have hwords : (words.card : ℂ) ≠ 0 := by
    have hmem : f ∈ words := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨f, hmem⟩).ne'
  have hsign : coord (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ f)) ≠ 0 := by
    have hs := monomialCoord_word_sq f hf
    have hb : (fun i => (Pi.single (f i) 1 : GeneratorSpace d)) = b ∘ f := by
      funext i
      simp [b, Pi.basisFun_apply]
    rw [hb] at hs
    change coord (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ f)) ^ 2 = 1 at hs
    intro hz
    rw [hz] at hs
    norm_num at hs
  change coord (jetFiniteModePolynomial α q b weight K) =
    coord (jetFiniteModePolynomial α q b weight L) at h
  rw [jetFiniteModePolynomial_coord_eq_orderedSymbol K α q weight f hf hn hrec,
    jetFiniteModePolynomial_coord_eq_orderedSymbol L α q weight f hf hn hrec] at h
  exact mul_left_cancel₀ hw (mul_right_cancel₀ hsign (mul_left_cancel₀ hwords h))

/-- Pass finite-volume equality of tested exterior coordinates to the
bulk ordered symbol at a limiting reciprocal tuple. Absolute summability
is needed only at the tested degree, for the finitely many jet labels.
The finite dimensions and Fourier weights may vary with the torus
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem JetKernel.symbol_eq_of_finiteModeCoord_limits
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ}
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hK : ∀ m : Fin (n + 2) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
        ‖K.value (n + 2) (fun k => (α k, m k)) x.val‖))
    (hL : ∀ m : Fin (n + 2) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
        ‖L.value (n + 2) (fun k => (α k, m k)) x.val‖))
    (d : ι → ℕ)
    (αi : (i : ι) → Fin (2 * d i) → Fin 4)
    (qi : (i : ι) → Fin (2 * d i) → ℝ × ℝ)
    (f : (i : ι) → Fin (n + 2) → Fin (2 * d i))
    (weight : ι → ℕ → ℂ)
    (hqi : Tendsto (fun i => qi i ∘ f i) l (𝓝 q))
    (htest : ∀ᶠ i in l, αi i ∘ f i = α ∧ Function.Injective (f i) ∧
      n < 2 * d i ∧ weight i n ≠ 0 ∧
      InfraredReciprocalMomentum
        (∑ k, infraredPhysicalMomenta p (αi i ∘ f i) (qi i ∘ f i) k) ∧
      let b := Pi.basisFun ℂ (Fin (2 * d i))
      let coord := (monomialBasis (d i)).coord (Finset.univ.image (f i))
      coord (jetFiniteModePolynomial (αi i) (qi i) b (weight i) K) =
        coord (jetFiniteModePolynomial (αi i) (qi i) b (weight i) L)) :
    K.symbol (n + 1) α q = L.symbol (n + 1) α q := by
  have he : (fun i => K.symbol (n + 1) α (qi i ∘ f i)) =ᶠ[l]
      (fun i => L.symbol (n + 1) α (qi i ∘ f i)) := by
    filter_upwards [htest] with i ⟨ha, hf, hn, hw, hr, hc⟩
    simpa only [ha] using
      jetFiniteModePolynomial_symbol_eq_of_coord_eq (αi i) (qi i) (weight i)
        (f i) hf hn hw hr hc
  have hKt := ((K.symbol_continuous (n + 1) α hK).tendsto q).comp hqi
  have hLt := ((L.symbol_continuous (n + 1) α hL).tendsto q).comp hqi
  exact tendsto_nhds_unique (hKt.congr' he) hLt

end TiltedIsing.Impl.RG
