-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularPhysicalRow
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand
import Mathlib.Tactic

/-! # Reading a regular support coefficient in any physical output order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

private theorem ultraviolet_ιMulti_finCongr {d k l : ℕ}
    (h : k = l) (v : Fin k → Fin (2 * d)) :
    ExteriorAlgebra.ιMulti ℂ l (fun j => (Pi.single (v (finCongr h.symm j)) 1 : GeneratorSpace d)) =
      ExteriorAlgebra.ιMulti ℂ k (fun j => (Pi.single (v j) 1 : GeneratorSpace d)) := by
  subst l
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a balanced injective physical output word, its exterior sign and
vertex phases turn the regular moving support coefficient into the
periodized bulk fibre based at the word's first site. The chosen
enumeration in the support definition is eliminated before any bound
is taken (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_regularBulkFibreCoordinate_eq_orderedFibre
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → RGPlanarPattern)
    (hi : ∀ j, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p j) : Set HexVertex))
    (hsmall : ∀ j, (rgPlanarPatternSize (p j) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d))) (n : ℕ) (hU : U.card = n + 2)
    (order : Fin (n + 2) ≃ U)
    (hbal : (Finset.univ.filter fun j => (out (order j).val).2 = true).card =
      (Finset.univ.filter fun j => (out (order j).val).2 = false).card) :
    let Γ := rgPeriodLattice T.basis
    let canon := (finCongr hU.symm).trans
      ((finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm)
    let pos (e : Fin (n + 2) ≃ U) j := (out (e j).val).1
    let b (e : Fin (n + 2) ≃ U) j := (out (e j).val).2
    let row (e : Fin (n + 2) ≃ U) : TorusFirstStepImageRow Γ n :=
      (b e, fun j => pos e j.succ - pos e 0)
    let g e := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n (row e) j, b e j)
    let sign e := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (e j).val 1))
    let f e := lastMode_movingBulkRowTerm Q L M D member r sites T y n (row e)
    let fibre e := ∑ k : Fin (m + 1) → Bool,
      ∑' z : (Fin (m + 1) → Γ) × (Fin (n + 1) → Γ),
        f e (z.2, ⟨m, fun j => (firstBulkTranslatePattern
          ((z.1 j).val - infraredTorusImageEquiv Γ (pos e 0, 0)) (p j), k j)⟩)
    Summable (fun z => ‖f canon z‖) →
    g order * (sign order * lastMode_regularBulkFibreCoordinate Q L M p hi y D member r out sites U /
      ((m + 1).factorial : ℂ)) = fibre order := by
  intro Γ canon pos b row g sign f fibre hs
  let σ : Equiv.Perm (Fin (n + 2)) := order.trans canon.symm
  have he' : σ.trans canon = order := by
    ext j
    simp [σ]
  have hpos : pos canon ∘ σ = pos order := funext fun j =>
    congrArg (fun k : U => (out k.val).1) (Equiv.congr_fun he' j)
  have hb : b canon ∘ σ = b order := funext fun j =>
    congrArg (fun k : U => (out k.val).2) (Equiv.congr_fun he' j)
  have hcard (c : Bool) : (Finset.univ.filter fun j => b canon j = c).card =
      (Finset.univ.filter fun j => b order j = c).card := by
    apply Finset.card_bij (fun j _ => σ.symm j)
    · intro j hj
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hb, Function.comp_apply, Equiv.apply_symm_apply] using hj
    · exact fun _ _ _ _ h => σ.symm.injective h
    · intro j hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hb, Function.comp_apply] using hj
  have hbc : (Finset.univ.filter fun j => b canon j = true).card =
      (Finset.univ.filter fun j => b canon j = false).card := by
    simpa only [hcard] using hbal
  have hperm : fibre order / g order = (σ.sign : ℂ) * (fibre canon / g canon) := by
    simp only [fibre, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := lastMode_movingBulkRowFibre_div_gauge_reorder Q L M D member r sites
      ⟨m, fun j => (p j, k j)⟩ T y n (pos canon) (b canon) σ hbc
    simpa only [hpos, hb, row, f, g] using h
  have hsigma : sign order = (σ.sign : ℂ) * sign canon := by
    have hv (j : Fin (n + 2)) : (canon (σ j)).val = (order j).val :=
      congrArg Subtype.val (Equiv.congr_fun he' j)
    simpa only [sign, hv] using monomialCoord_perm (fun j => (canon j).val) σ U
  have hUimage : Finset.univ.image (fun j => (canon j).val) = U := by
    ext k
    constructor
    · rintro hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact (canon j).property
    · intro hk
      exact Finset.mem_image.mpr ⟨canon.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩
  have hsign : sign canon * sign canon = 1 := by
    have h := monomialCoord_image_sq (fun j => (canon j).val)
      (Subtype.val_injective.comp canon.injective)
    simpa only [hUimage, sign, pow_two] using h
  let E := lastModeUltravioletRelativeOutputLifts Γ (pos canon 0) (fun j => pos canon j.succ)
  let offset := ∏ j, torusFirstStepImageTwist T y n (b canon) j (E ⟨0, rfl⟩ j)
  let phase := ∏ j, torusFirstStepImageVertexPhase y
    (infraredTorusImageEquiv Γ (pos canon j, 0), b canon j)
  have hphase : phase * offset = g canon := by
    have hpos' : Fin.cons (α := fun _ => HexCoord ⧸ Γ) (pos canon 0)
        (fun j => pos canon j.succ) = pos canon := Fin.cons_self_tail _
    simpa only [hpos', phase, offset, g, row, E] using
      lastMode_ultravioletRelativeVertexPhases T y n (pos canon 0) (fun j => pos canon j.succ) (b canon) hbc
  let en : Fin U.card ≃ U := (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
  have hen : (∏ j : Fin U.card, torusFirstStepImageVertexPhase y
      (infraredTorusImageEquiv Γ ((out (en j).val).1, 0), (out (en j).val).2)) = phase :=
    ((finCongr hU.symm).prod_comp (fun j => torusFirstStepImageVertexPhase y
      (infraredTorusImageEquiv Γ ((out (en j).val).1, 0), (out (en j).val).2))).symm
  have hword : (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (en j).val 1)) = sign canon := by
    exact congrArg ((monomialBasis d).coord U) (ultraviolet_ιMulti_finCongr hU (fun j => (en j).val)).symm
  have hdecode (k : ℕ) (hk : U.card = k + 2) :
      let e := (finCongr hk.symm).trans en
      let c (j : Fin (k + 2)) := (out (e j).val).2
      let x (j : Fin (k + 2)) := (out (e j).val).1
      let l (j : Fin (k + 1)) := x j.succ
      let offset' := ∏ j, torusFirstStepImageTwist T y k c j
        (lastModeUltravioletRelativeOutputLifts Γ (x 0) l ⟨0, rfl⟩ j)
      let a := -infraredTorusImageEquiv Γ (x 0, 0)
      let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
        ⟨m, fun j => .inl (torusFirstTrees_projectPlanarPattern T
          (firstBulkTranslatePattern a (p j)) (lastMode_bulkTranslatePattern_quotient_inj a (p j) (hi j)))⟩
      lastMode_regularBulkFibreCoordinate Q L M p hi y D member r out sites U =
        offset'⁻¹ * ((((∏ j : Fin U.card, torusFirstStepImageVertexPhase y
          (infraredTorusImageEquiv Γ ((out (en j).val).1, 0), (out (en j).val).2))⁻¹) *
          (monomialBasis d).coord U
            (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (en j).val 1)) *
          ((m + 1).factorial : ℂ)) *
          ∑' z : (Fin (k + 1) → Γ) × {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
              ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
            lastMode_movingBulkRowTerm Q L M D member r sites T y k (c, fun j => l j - x 0)
              (z.1, z.2.val)) := by
    have hk' : k = U.card - 2 := by omega
    subst k
    unfold lastMode_regularBulkFibreCoordinate
    rw [dite_eq_left (show 2 ≤ U.card by omega)]
    rfl
  have hcoord : lastMode_regularBulkFibreCoordinate Q L M p hi y D member r out sites U =
      offset⁻¹ * ((phase⁻¹ * sign canon * ((m + 1).factorial : ℂ)) * fibre canon) := by
    have heq := hdecode n hU
    dsimp only at heq
    rw [hen, hword] at heq
    refine heq.trans ?_
    have hfibre := lastMode_movingPhysicalBulkFibre_eq_sum_labelled_of_summable Q L M sites D member r
      T hT y n (row canon) p (-infraredTorusImageEquiv Γ (pos canon 0, 0)) hsmall hi hs
    exact congrArg (fun z => offset⁻¹ * ((phase⁻¹ * sign canon * ((m + 1).factorial : ℂ)) * z))
      (by simpa only [fibre, f, row, b, pos, canon, en, sub_eq_add_neg] using hfibre)
  have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg : g order ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold torusFirstStepImageVertexPhase
    apply mul_ne_zero
    · cases b order j <;> simp [torusFirstStepImageColourSign]
    · exact torusFirstStepLocalGauge_ne_zero _ _
  rw [mul_comm (g order), ← eq_div_iff hg, hperm, hsigma, hcoord, ← hphase]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (σ.sign : ℂ) * (fibre canon * (phase⁻¹ * offset⁻¹)) *
        (sign canon * sign canon) * (((m + 1).factorial : ℂ) * ((m + 1).factorial : ℂ)⁻¹) := by
      ring
    _ = _ := by
      rw [hsign, mul_inv_cancel₀ hfac, mul_one, mul_one]

end TiltedIsing.Impl.Transfer
