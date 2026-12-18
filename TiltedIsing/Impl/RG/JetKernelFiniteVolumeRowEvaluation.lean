-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
import TiltedIsing.Impl.RG.InfraredTorusImageGram
import Mathlib.Tactic

/-! # All ordered Fourier symbols of a periodized representative

The jet labels are summed only after applying the finite-volume
Fourier identity to each anchored coefficient row.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The charged angular character on a leg of a bulk symbol. -/
@[expose] noncomputable def finiteVolumeJetChargeCharacter (α : Fin 4) (q : ℝ × ℝ) :
    AddChar (ℤ × ℤ) ℂ where
  toFun x := Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q
    (rgIntegerDisplacement x) : ℝ) : ℂ))
  map_zero_eq_one' := by simp [rgIntegerDisplacement, momentumPairing]
  map_add_eq_mul' x y := by
    rw [← Complex.exp_add]
    congr 1
    simp [rgIntegerDisplacement, momentumPairing]
    ring

/-- On the shifted reciprocal grid, each charged test has precisely the
prescribed boundary phase on every period. Both orientations use the
same sign convention as the ordered symbol. -/
theorem finiteVolumeJetChargeCharacter_grid_period
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (χ : AddChar Q[Γ] ℂ) (α : Fin 4) (γ : Γ) :
    finiteVolumeJetChargeCharacter α
      (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) γ.val =
        if α.val % 2 = 0 then (τ γ.val)⁻¹ else τ γ.val := by
  let q := infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  have hγ : (γ.val : Q[Γ]) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr γ.property
  have hw : Complex.exp (Complex.I * (momentumPairing q (γ.val.1, γ.val.2) : ℂ)) =
      (τ γ.val)⁻¹ := by
    simpa only [hγ, AddChar.map_zero_eq_one, mul_one] using
      infraredShiftedCharacter_planeWave Γ τ hτ χ γ.val
  change Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q
    (γ.val.1, γ.val.2) : ℝ) : ℂ)) = _
  unfold jetLabelSign
  split_ifs
  · simpa only [one_mul] using hw
  · simp only [neg_mul, one_mul, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hw, inv_inv]

/-- Ordered symbol read from a quotient row at allowed external momenta.
The lifts in the Fourier phases are the same lifts used by periodization. -/
@[expose] noncomputable def finiteVolumeJetRowSymbol
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (K : FiniteVolumeJetRows Γ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) : ℂ :=
  ∑ m : Fin (n + 2) → JetMultiIndex,
    (∑' x : Fin (n + 1) → Q[Γ], K n (fun i => (α i, m i)) x *
      ∏ j : Fin (n + 1),
        finiteVolumeJetChargeCharacter (α j.succ) (q j.succ) (infraredTorusImageEquiv Γ (x j, 0))) *
    jetWordMultiplier α m q

private theorem finiteVolumeJetChargeCharacter_product
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (x : Fin (n + 1) → ℤ × ℤ) :
    (∏ j : Fin (n + 1), finiteVolumeJetChargeCharacter (α j.succ) (q j.succ) (x j)) =
      Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) * momentumPairing (q i)
        (rgIntegerDisplacement ((Fin.cons 0 x : Fin (n + 2) → ℤ × ℤ) i))) : ℂ)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, rgIntegerDisplacement, Int.cast_zero,
    Prod.fst_zero, Prod.snd_zero, momentumPairing, mul_zero, add_zero, zero_add, Complex.ofReal_zero,
    Finset.mul_sum,
    Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  change Complex.exp _ = _
  simp [momentumPairing, rgIntegerDisplacement]

set_option backward.isDefEq.respectTransparency false in
/-- Periodizing a summable bulk kernel and sampling its symbol commute
in every ordered degree, with all derivative factors and twists intact. -/
theorem JetKernel.periodizedRelativeRow_symbol_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 4 → AddChar Γ ℂ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hchar : ∀ i, (finiteVolumeJetChargeCharacter (α i) (q i)).compAddMonoidHom
      Γ.subtype = τ (α i))
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    finiteVolumeJetRowSymbol Γ
      (fun n a => K.periodizedRelativeRow Γ (n + 1) a (fun i => τ (a i.succ).1)) n α q =
      K.symbol (n + 1) α q := by
  unfold finiteVolumeJetRowSymbol JetKernel.symbol
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  let a := fun i => (α i, m i)
  let χ := fun j : Fin (n + 1) => finiteVolumeJetChargeCharacter (α j.succ) (q j.succ)
  let e := jetAnchoredTailEquiv (n + 1)
  let f := fun x : Fin (n + 1) → ℤ × ℤ => K.value (n + 2) a (Fin.cons 0 x)
  have hχ (j : Fin (n + 1)) (x : ℤ × ℤ) : ‖χ j x‖ = 1 := by
    unfold χ finiteVolumeJetChargeCharacter
    exact Complex.norm_exp_I_mul_ofReal _
  have hf : Summable (fun x => ‖f x‖) := by
    change Summable (fun x => ‖K.value (n + 2) a (e x).val‖)
    exact (e.summable_iff (f := fun z => ‖K.value (n + 2) a z.val‖)).mpr
      (hK.pinned_summable hκ hρ hs n a)
  have ht (i : Fin (n + 1)) : (χ i).compAddMonoidHom Γ.subtype = τ (α i.succ) :=
    hchar i.succ
  change (∑' x, finiteVolumeRelativePeriodization Γ (fun i => τ (α i.succ)) f x *
      ∏ j, χ j (infraredTorusImageEquiv Γ (x j, 0))) = _
  have hp := finiteVolumeRelativePeriodization_pairing Γ χ hχ f hf
  rw [show (fun i => (χ i).compAddMonoidHom Γ.subtype) = fun i => τ (α i.succ)
    from funext ht] at hp
  letI : DecidableEq (Fin (n + 1)) := fun x y => Classical.propDecidable (x = y)
  rw [← tsum_fintype (L := SummationFilter.unconditional _)
    (f := fun x : Fin (n + 1) → Q[Γ] =>
    finiteVolumeRelativePeriodization Γ (fun i => τ (α i.succ)) f x *
      ∏ j, χ j (infraredTorusImageEquiv Γ (x j, 0)))] at hp
  let F (x : RGAnchoredPositionTuple (n + 1)) :=
    K.value (n + 2) a x.val * Complex.exp (Complex.I *
      ((∑ i, jetLabelSign (α i) * momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))
  calc
    _ = ∑' x, f x * ∏ j, χ j (x j) := hp
    _ = ∑' x, F (e x) := by
      apply tsum_congr
      intro x
      have hphase := finiteVolumeJetChargeCharacter_product n α q x
      exact congrArg (fun z => f x * z) hphase
    _ = ∑' x, F x := e.tsum_eq F

/-- Evaluate the quotient rows as an exterior polynomial on finitely
many modes, with the same degree and normalization conventions as the
bulk finite-mode restriction. -/
@[expose] noncomputable def finiteVolumeJetRowPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ) : Algebra d :=
  ∑ n ∈ Finset.range (2 * d), ∑ a : Fin (n + 2) → M,
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
      (weight n * finiteVolumeJetRowSymbol Γ K n (α ∘ a) (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)
    else 0

/-- The finite representative of an arbitrary finite-norm bulk
kernel gives its actual exterior polynomial on the allowed modes. -/
theorem JetKernel.periodizedRelativeRow_polynomial_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {M : Type*} [Fintype M] {d : ℕ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (τ : Fin 4 → AddChar Γ ℂ)
    (hchar : ∀ m, (finiteVolumeJetChargeCharacter (α m) (q m)).compAddMonoidHom
      Γ.subtype = τ (α m))
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    finiteVolumeJetRowPolynomial Γ p α q ψ weight
      (fun n a => K.periodizedRelativeRow Γ (n + 1) a (fun i => τ (a i.succ).1)) =
      jetFiniteModePolynomial α q ψ weight K := by
  classical
  unfold finiteVolumeJetRowPolynomial jetFiniteModePolynomial
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [K.periodizedRelativeRow_symbol_eq Γ τ n (α ∘ a) (q ∘ a)
      (fun i => hchar (a i)) hκ hρ hs hK]
  · rfl

/-- The periodized representative implements the same Taylor
subtraction on the actual finite slow exterior algebra. -/
theorem finiteVolumeJetRowPolynomial_F54_trim
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction)
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (τ : Fin 4 → AddChar Γ ℂ)
    (hchar : ∀ m, (finiteVolumeJetChargeCharacter (α m) (q m)).compAddMonoidHom
      Γ.subtype = τ (α m))
    (hq : ∀ m, momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k)
    (hball : ∀ q : ℝ × ℝ, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k →
      momentumNorm q ≤ W.radius)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (K : JetKernel W.fermiPoint)
    (hK : K.FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell k).FiniteAt κ ρ s) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    finiteVolumeJetRowPolynomial Γ W.fermiPoint α q ψ weight
      (fun n a => (K.trim D.shell k).periodizedRelativeRow Γ (n + 1) a
        (fun i => τ (a i.succ).1)) =
      jetFiniteModePolynomial α q ψ weight K -
        jetFiniteModePolynomial α q ψ weight
          (JetKernel.localize W.fermiPoint (infraredScale D.shell k)
            (K.localReadout (infraredScale D.shell k))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  rw [(K.trim D.shell k).periodizedRelativeRow_polynomial_eq Γ α q ψ weight τ hchar
    hκ.le hρ hs htrim]
  exact jetFiniteModePolynomial_F54_trim D k W α q ψ weight hq hball hR hκ hρ hs K hK htrim

end TiltedIsing.Impl.RG
