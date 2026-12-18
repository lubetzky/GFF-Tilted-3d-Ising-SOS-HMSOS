-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import all TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # The trimmed native transfer on torus word families

The unit local density `nativeSourceUnit` is even and invariant under the retained
translations, and the trimmed transfer `nativeReceivingRemainder` preserves both
properties on the selected disc, hence so do all its iterates.

A single marked Dirac atom of one chirality, with no derivatives, restores exactly a
multiple of the diagonal local quadratic of that chirality
(`nativeSuccessorPairedJetWord_markedPairAtom`); with the amplitude
`nativeSourceUnitAtomAmplitude` it is the unit itself (`nativeSourceUnitAtomWord_eq`).

Consequently, a word family representing the transfer `T_j x` on the outgoing mask,
followed by the marked atom of amplitude `-read_{j+1}(T_j x)` times the unit amplitude,
represents the trimmed transfer `R_j x` (`hasSum_remainderReads_of_transferReads`).
At finite period the zero-mode probe of the Taylor remainder rows is not zero (the
antiperiodic zero mode carries momentum `π/T`), so the probe of `T_j x` is not the
amplitude of the restored `(w,w)` contact alone; the appended atom is the exact form of the
trim. Its amplitude combines with that contact into the probe of the remaining rows. -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-! ### Parity and translation of the unit and of the trimmed transfer -/

/-- The unit local density is invariant under every retained translation. -/
theorem nativeOrdinaryTranslate_nativeSourceUnit (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (T : ℝ) (z : ℝ × ℝ) :
    nativeOrdinaryTranslate (packet7InitialRadius D) L T z (nativeSourceUnit D g w L j) =
      nativeSourceUnit D g w L j := by
  simp only [nativeSourceUnit, map_smul, nativeOrdinaryTranslate_quadratic]

/-- On the selected disc, the trimmed transfer preserves translation invariance. -/
theorem selectedReceivingRemainder_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (T : ℝ) (x : Alg (irDim c L)),
        (∀ z, nativeOrdinaryTranslate c L T z x = x) →
        ∀ z, nativeOrdinaryTranslate c L T z (nativeReceivingRemainder D g w L j x) =
          nativeReceivingRemainder D g w L j x := by
  obtain ⟨d, hd, H⟩ := selectedReceivingTransfer_translate M
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide j T x hx z
  simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply]
  rw [map_sub, map_smul, H i g hg L hL hSide j T z x, hx z,
    nativeOrdinaryTranslate_nativeSourceUnit]

/-- On the selected disc, every remainder evolution preserves parity and translation
invariance; in particular so does every trimmed iterate of a unit birth. -/
theorem selectedRemainderEvolution_even_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (T : ℝ) (t j : ℕ) (x : Alg (irDim c L)),
        parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
        let y := sourceRemainderEvolution (nativeReceivingRemainder D g w L) t j x
        parityMap _ y = y ∧ ∀ z, nativeOrdinaryTranslate c L T z y = y := by
  obtain ⟨d, hd, H⟩ := selectedReceivingRemainder_translate M
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide T t j x hx hxT
  induction j with
  | zero => exact ⟨hx, hxT⟩
  | succ j ih =>
    simp only [sourceRemainderEvolution]
    split_ifs
    · simp only [LinearMap.comp_apply]
      exact ⟨parityMap_nativeReceivingRemainder D g w L j ih.1,
        H i g hg w L hL hSide j T _ ih.2⟩
    · exact ⟨hx, hxT⟩

/-- The unit and its trimmed transfers are even and translation invariant on the
selected disc. -/
theorem selectedBirthIterate_even_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (T : ℝ) (t j : ℕ),
        let R := nativeReceivingRemainder D g w L
        let y := sourceRemainderEvolution R (t+1) j (R t (nativeSourceUnit D g w L t))
        parityMap _ y = y ∧ ∀ z, nativeOrdinaryTranslate c L T z y = y := by
  obtain ⟨d, hd, H⟩ := selectedRemainderEvolution_even_translate M
  obtain ⟨d', hd', H'⟩ := selectedReceivingRemainder_translate M
  refine ⟨min d d', lt_min hd hd', ?_⟩
  intro i g hg D c w L hL hSide T t j R
  exact H i g (hg.trans_le (min_le_left _ _)) w L hL hSide T (t+1) j _
    (parityMap_nativeReceivingRemainder D g w L t (parityMap_nativeSourceUnit D g w L t))
    (H' i g (hg.trans_le (min_le_right _ _)) w L hL hSide t T _
      (nativeOrdinaryTranslate_nativeSourceUnit D g w L t T))

/-! ### The marked pair atom restores the diagonal local quadratic -/

private theorem coord_phiPair_eq_zero_of_ne {m : ℕ} (u : Finset (Fin (4*m))) (i : Fin m)
    (hu : u ≠ {phiIdx i false, phiIdx i true}) :
    (basis m).coord u (phi false i * phi true i) = 0 := by
  have hlt : phiIdx i false < phiIdx i true := by simp [phiIdx, Fin.lt_def]
  rw [phi, phi, ← basis_pair hlt, coord_basis, ite_eq_right_iff]
  exact fun h => absurd h.symm hu

private theorem phiPair_supported (c L T : ℝ) (i : Fin (irDim c L)) :
    let u : Finset (Fin (4*irDim c L)) := {phiIdx i false, phiIdx i true}
    ¬ (u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
      ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) := by
  intro u
  have hne : phiIdx i false ≠ phiIdx i true := by simp [phiIdx_inj]
  have hP (p : Bool) : InPhiBlock (phiIdx i p) := by
    have ha := i.isLt
    cases p <;> simp only [InPhiBlock, phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  push Not
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hP false
    · rw [Finset.mem_singleton.mp hk]; exact hP true
  · intro z
    rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton,
      kineticTranslation_phiIdx, kineticTranslation_phiIdx, ← Complex.exp_add]
    rw [← Complex.exp_zero]
    congr 1
    simp only [Bool.false_eq_true, ite_false, ite_true, referenceDensityTorusRawFourierPhase,
      Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring

private theorem coord_localQuadratic_diag (c L : ℝ) (w : ℤˣ) (u : Finset (Fin (4*irDim c L))) :
    (basis _).coord u (localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0))) =
      ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L, (if i.2 = w then -1 else 0) *
        (basis _).coord u (phi false (irEquiv c L i) * phi true (irEquiv c L i)) := by
  classical
  simp only [localQuadratic, map_smul, smul_eq_mul, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
  split_ifs <;> simp

private theorem barePairRead_eq (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (χ : Bool) :
    nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (nativePositionLocalPairColors χ) (fun _ => []) 0 =
    ∑ j : IRPair c L, (if decide (j.2 = 1) = χ then -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) else 0) *
      (basis _).coord u (phi false (irEquiv c L j) * phi true (irEquiv c L j)) := by
  classical
  let x₀ (j : IRPair c L) : ℂ := if decide (j.2 = 1) = χ then ((T : ℂ)^2)⁻¹ * -a⁻¹ else 0
  let x₁ (j : IRPair c L) : ℂ := if decide (j.2 = 1) = χ then ((T : ℂ)^2)⁻¹ * a⁻¹ else 0
  have hv₀ : nativeOrdinaryOccurrenceJet c L T a (χ, true) [] 0 =
      ∑ j, x₀ j • (Pi.single (phiIdx (irEquiv c L j) false) 1 : Gen (irDim c L)) := by
    unfold nativeOrdinaryOccurrenceJet
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x₀]
    split_ifs <;> simp_all [referenceDensityTorusRawFourierPhase, smul_smul]
  have hv₁ : nativeOrdinaryOccurrenceJet c L T a (χ, false) [] 0 =
      ∑ j, x₁ j • (Pi.single (phiIdx (irEquiv c L j) true) 1 : Gen (irDim c L)) := by
    unfold nativeOrdinaryOccurrenceJet
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x₁]
    split_ifs <;> simp_all [referenceDensityTorusRawFourierPhase, smul_smul]
  have hRead : nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (nativePositionLocalPairColors χ) (fun _ => []) 0 =
      (basis _).coord u (ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (χ, true) [] 0) *
        ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (χ, false) [] 0)) := by
    unfold nativeOrdinaryLabelledRetainedRead
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rfl
  rw [hRead, hv₀, hv₁, iota_sum_single, iota_sum_single, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
  · simp only [x₀, x₁, smul_mul_smul_comm, map_smul, smul_eq_mul, phi]
    split_ifs <;> ring
  · intro j' _ hj'
    by_cases h₀ : decide (j.2 = 1) = χ
    · by_cases h₁ : decide (j'.2 = 1) = χ
      · have hw : j.2 = j'.2 := units_eq_of_decide_eq (h₀.trans h₁.symm)
        have hn : ((irEquiv c L).symm (irEquiv c L j)).1 ≠
            ((irEquiv c L).symm (irEquiv c L j')).1 := by
          simp only [Equiv.symm_apply_apply]
          exact fun h => hj' (Prod.ext h hw).symm
        have hz := coord_phi_mul_phi_eq_zero_of_neutral c L T hT u hNeutral _ _ hn
        simp only [phi] at hz
        rw [smul_mul_smul_comm, map_smul, hz, smul_zero]
      · simp [x₁, h₁]
    · simp [x₀, h₀]
  · simp

/-- **The marked pair atom.** A marked Dirac atom with the ordered pair colors of
chirality `w` and no derivatives restores `α a⁻² (L/T)²` times the diagonal local
quadratic of chirality `w`. -/
theorem nativeSuccessorPairedJetWord_markedPairAtom (c L T : ℝ) [Fact (0 < T)] (hL : L ≠ 0)
    (a : ℂ) (w : ℤˣ) (α : ℂ) :
    nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (MeasureTheory.VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α) =
    (α * a⁻¹^2 * ((L : ℂ)/T)^2) •
      localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
  classical
  have hT : 0 < T := Fact.out
  have hFin : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α).variation := by
    infer_instance
  refine (basis _).ext_elem fun u => ?_
  change (basis _).coord u _ = (basis _).coord u _
  rw [map_smul, smul_eq_mul, coord_localQuadratic_diag]
  by_cases hS : u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
      ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1
  · rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported c L T a u even_two two_pos
      _ _ _ hS]
    rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro i _
    rw [coord_phiPair_eq_zero_of_ne u _ fun h => phiPair_supported c L T _ (h ▸ hS), mul_zero]
  · push Not at hS
    have hN := hS.2.2
    rw [nativePositionContactAtom_coord c L T a u hN]
    have hR := barePairRead_eq c L T hT a u hN (decide (w = 1))
    simp only [List.map_nil] at hR ⊢
    rw [hR, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdec : (decide (i.2 = 1) = decide (w = 1)) ↔ i.2 = w :=
      ⟨units_eq_of_decide_eq, fun h => by rw [h]⟩
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    split_ifs with h1 h2 h2
    · field_simp
    · exact absurd (hdec.mp h1) h2
    · exact absurd (hdec.mpr h2) h1
    · ring

/-- The amplitude of the marked atom that restores the unit local density. -/
@[expose] noncomputable def nativeSourceUnitAtomAmplitude (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) : ℂ :=
  let c := packet7InitialRadius D
  nativeDivisor D g j * ((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ * (c/2 : ℂ)^2

/-- **The unit is one marked atom.** -/
theorem nativeSourceUnitAtomWord_eq (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    nativeSuccessorPairedJetWord c L (c/2*L) a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (MeasureTheory.VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        (nativeSourceUnitAtomAmplitude D g j)) = nativeSourceUnit D g w L j := by
  intro c a
  have hc : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  have hs := (packet7C3Parameters D).sqrtDisc_pos
  have hp : 0 < (c/2)^3 * (packet7C3Parameters D).sqrtDisc := by positivity
  rw [nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w, nativeSourceUnit]
  congr 1
  have ha : a⁻¹ ^ 2 = (((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt hp.le]
  have hp' : (((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hp.ne'
  have hc' : ((c/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc0 : ((packet7InitialRadius D : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simp only [c] at hc; linarith)
  have hs0 : (((packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [ha, nativeSourceUnitAtomAmplitude]
  simp only [c] at hp' hc' ⊢
  push_cast at hp' hc' ⊢
  field_simp

/-! ### The trim on representing families -/

/-- **The trimmed transfer on word families.** If the words `words l` represent the
transfer `T_j x` on the outgoing mask, then the same words followed by one marked atom of
amplitude `-read_{j+1}(T_j x)` times the unit amplitude represent the trimmed transfer
`R_j x` on the outgoing mask. -/
theorem hasSum_remainderReads_of_transferReads (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    {ι : Type*} (words : ι → Alg (irDim (packet7InitialRadius D) L))
    (x : Alg (irDim (packet7InitialRadius D) L))
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    (hread : ∀ Z, read (nativeReceivingLowModeProjection (packet7InitialRadius D) L (j+1) Z) =
      read Z)
    (h : HasSum (fun l => read (words l))
      (read (nativeReceivingLowModeProjection (packet7InitialRadius D) L (j+1)
        (nativeReceivingTransfer D g L j x)))) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let p := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)
    let atom := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (MeasureTheory.VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        (-p * nativeSourceUnitAtomAmplitude D g (j+1)))
    HasSum (Sum.elim (fun l => read (words l)) (fun _ : Unit => read atom))
      (read (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingRemainder D g w L j x))) := by
  intro c a p atom
  have hatom : atom = -p • nativeSourceUnit D g w L (j+1) := by
    have hc : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
    have hs := (packet7C3Parameters D).sqrtDisc_pos
    have hp : 0 < (c/2)^3 * (packet7C3Parameters D).sqrtDisc := by positivity
    simp only [atom]
    rw [nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w,
      ← nativeSourceUnitAtomWord_eq D g w hL (j+1),
      nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w, smul_smul]
    ring_nf
  have h2 : HasSum (Sum.elim (fun l => read (words l)) (fun _ : Unit => read atom) ∘ Sum.inr)
      (read (nativeReceivingLowModeProjection c L (j+1) (-(p • nativeSourceUnit D g w L (j+1))))) := by
    rw [hread, ← neg_smul, ← hatom]
    exact hasSum_single () fun b hb => absurd (Subsingleton.elim b ()) hb
  have h1 : HasSum (Sum.elim (fun l => read (words l)) (fun _ : Unit => read atom) ∘ Sum.inl)
      (read (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j x))) := h
  have hR : nativeReceivingRemainder D g w L j x =
      nativeReceivingTransfer D g L j x + -(p • nativeSourceUnit D g w L (j+1)) := by
    simp only [p]
    rw [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, sub_eq_add_neg]
  rw [hR, map_add, map_add]
  exact HasSum.sum h1 h2

end TiltedIsing.Impl.Reference.Packet7R1
