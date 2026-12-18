-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickReciprocalRouting
import TiltedIsing.Impl.RG.CriticalFlowReferenceWickValence
import Mathlib.Tactic

/-! # Removing periodization from the simultaneous Wick constraints -/

public section

open Classical Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Integer translates used in the reference torus periodization. -/
@[expose] def referenceShiftSet : Finset ℤ := {-1, 0, 1}

/-- A single coordinate of a reciprocal image in the periodization. -/
abbrev ReferenceShift := {j : ℤ // j ∈ referenceShiftSet}

/-- Lift a routed momentum from its central representative to one of its reciprocal images. -/
@[expose] noncomputable def referenceShiftAt (p : ReferenceSamplingPlane)
    (s : ReferenceShift × ReferenceShift) : ReferenceSamplingPlane :=
  WithLp.toLp 2 ![infraredCentralRep (p 0 : UnitAddCircle) + (s.1.val : ℝ),
    infraredCentralRep (p 1 : UnitAddCircle) + (s.2.val : ℝ)]

private theorem referenceShiftAt_injective (p : ReferenceSamplingPlane) :
    Function.Injective (referenceShiftAt p) := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    have h₀ := congrArg (fun x : ReferenceSamplingPlane => x 0) h
    change _ + (a.1.val : ℝ) = _ + (b.1.val : ℝ) at h₀
    exact_mod_cast add_left_cancel h₀
  · apply Subtype.ext
    have h₁ := congrArg (fun x : ReferenceSamplingPlane => x 1) h
    change _ + (a.2.val : ℝ) = _ + (b.2.val : ℝ) at h₁
    exact_mod_cast add_left_cancel h₁

/-- The selected image differs from the incoming momentum by a reciprocal lattice point. -/
theorem referenceShiftAt_reciprocal (p : ReferenceSamplingPlane)
    (s : ReferenceShift × ReferenceShift) :
    ∃ z : Fin 2 → ℤ, referenceShiftAt p s = p + referenceLatticePoint z := by
  have h (i : Fin 2) : ∃ z : ℤ, (referenceShiftAt p s i) - p i = (z : ℝ) := by
    have hrep : ((infraredCentralRep (p i : UnitAddCircle) : ℝ) : UnitAddCircle) =
        (p i : UnitAddCircle) :=
      (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply _
    have hs (j : ℤ) : ((j : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨j, by simp⟩
    have hcoe : ((referenceShiftAt p s i - p i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      fin_cases i <;>
        simpa [referenceShiftAt, hs, sub_eq_zero] using hrep
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp hcoe
    exact ⟨z, by simpa using hz.symm⟩
  choose z hz using h
  refine ⟨z, ?_⟩
  apply WithLp.ofLp_injective
  funext i
  change referenceShiftAt p s i = p i + (z i : ℝ)
  linarith [hz i]

private theorem referenceShiftAt_exists_of_norm_lt_one (p : ReferenceSamplingPlane)
    (hp : ‖p‖ < 1) : ∃ s, referenceShiftAt p s = p := by
  have h (i : Fin 2) : ∃ j : ReferenceShift,
      infraredCentralRep (p i : UnitAddCircle) + (j.val : ℝ) = p i := by
    let t := infraredCentralRep (p i : UnitAddCircle)
    have hcoe : (t : UnitAddCircle) = (p i : UnitAddCircle) :=
      (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply _
    have ht : t ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      ((AddCircle.equivIoc 1 (-(1 / 2 : ℝ))) (p i : UnitAddCircle)).property
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff 1).mp
      (by rw [AddCircle.coe_sub, hcoe, sub_self] : ((p i - t : ℝ) : UnitAddCircle) = 0)
    have hj' : (j : ℝ) = p i - t := by simpa using hj
    have hpi : |p i| < 1 := (PiLp.norm_apply_le p i).trans_lt hp
    have hlow : (-2 : ℝ) < (j : ℝ) := by linarith [ht.2, (abs_lt.mp hpi).1]
    have hupp : (j : ℝ) < 2 := by linarith [ht.1, (abs_lt.mp hpi).2]
    have hlow' : (-2 : ℤ) < j := by exact_mod_cast hlow
    have hupp' : j < (2 : ℤ) := by exact_mod_cast hupp
    refine ⟨⟨j, ?_⟩, by change t + (j : ℝ) = p i; linarith⟩
    simp only [referenceShiftSet, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨s₀, h₀⟩ := h 0
  obtain ⟨s₁, h₁⟩ := h 1
  refine ⟨(s₀, s₁), ?_⟩
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Expand the actual torus periodization into the finite set of reciprocal images. -/
theorem referencePeriodizedTorus_eq_shiftSum (f : ReferenceSamplingPlane → ℂ)
    (p : ReferenceSamplingPlane) :
    referencePeriodizedTorus (fun t => f (WithLp.toLp 2 t)) (fun i => (p i : UnitAddCircle)) =
      ∑ s : ReferenceShift × ReferenceShift, f (referenceShiftAt p s) := by
  rw [Fintype.sum_prod_type]
  unfold referencePeriodizedTorus referencePeriodize
  exact (Finset.sum_attach referenceShiftSet
    (fun a => ∑ b ∈ referenceShiftSet, f
      (WithLp.toLp 2 ![infraredCentralRep (p 0 : UnitAddCircle) + (a : ℝ),
        infraredCentralRep (p 1 : UnitAddCircle) + (b : ℝ)]))).symm.trans (by
          apply Finset.sum_congr rfl
          intro a _
          exact (Finset.sum_attach referenceShiftSet
            (fun b => f (WithLp.toLp 2 ![infraredCentralRep (p 0 : UnitAddCircle) + (a.val : ℝ),
              infraredCentralRep (p 1 : UnitAddCircle) + (b : ℝ)]))).symm)

/-- After imposing the simultaneous vertex constraints, the product of
the tree periodizations agrees with the unperiodized spectral product.
The only contributing reciprocal image is the actual route, as long as
the support and original incident-line count fit inside one reciprocal
spacing at each unpinned vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.periodizedTreeProduct_eq_of_lineBounds
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (f : Fin q → ReferenceSamplingPlane → ℂ) (R : ℝ) (hR : R < 1)
    (hf : ∀ e p, f e p ≠ 0 → ‖p‖ ≤ R)
    (hmargin : ∀ u, u ≠ G.root → ‖a u‖ +
      (((Finset.univ : Finset (Fin q)).filter fun e =>
        (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)).card : ℝ) * R < 1) :
    let p := G.routeMomenta a k
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    let T := {v : V // v ≠ G.root}
    (∏ e : L, f e.val (k e)) * (∏ v : T,
      referencePeriodizedTorus (fun t => f (G.parentLine v) (WithLp.toLp 2 t))
        (fun i => (p (G.parentLine v) i : UnitAddCircle))) =
      (∏ e : L, f e.val (k e)) * ∏ v : T, f (G.parentLine v) (p (G.parentLine v)) := by
  intro p L T
  by_cases hloop : (∏ e : L, f e.val (k e)) = 0
  · simp only [hloop, zero_mul]
  congr 1
  simp only [referencePeriodizedTorus_eq_shiftSum]
  rw [Fintype.prod_sum]
  let Φ (s : T → ReferenceShift × ReferenceShift) (v : T) :=
    referenceShiftAt (p (G.parentLine v)) (s v)
  let U (s : T → ReferenceShift × ReferenceShift) := ∏ v : T, f (G.parentLine v) (Φ s v)
  have hroute (s : T → ReferenceShift × ReferenceShift) (hs : U s ≠ 0) :
      ∀ v, Φ s v = p (G.parentLine v) := by
    choose z hz using fun v : T => referenceShiftAt_reciprocal (p (G.parentLine v)) (s v)
    let Z : Fin q → Fin 2 → ℤ := Sum.elim z (fun _ : L => 0) ∘ G.treeLoopEquiv.symm
    have hZ (e : L) : Z e.val = 0 := by
      have he : G.treeLoopEquiv.symm e.val = Sum.inr e :=
        G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inr e)
      simp only [Z, Function.comp_apply, he, Sum.elim_inr]
    have hZ' (v : T) : Z (G.parentLine v) = z v := by
      have hv : G.treeLoopEquiv.symm (G.parentLine v) = Sum.inl v :=
        G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inl v)
      simp only [Z, Function.comp_apply, hv, Sum.elim_inl]
    have hK (e : Fin q) : ‖p e + referenceLatticePoint (Z e)‖ ≤ R := by
      obtain ⟨i, rfl⟩ := G.treeLoopEquiv.surjective e
      cases i with
      | inl v =>
        simp only [G.treeLoopEquiv_inl, hZ', ← hz]
        exact hf _ _ (fun h => hs (Finset.prod_eq_zero (Finset.mem_univ v) h))
      | inr e =>
        simp only [G.treeLoopEquiv_inr, hZ, p, G.routeMomenta_loop]
        have hz₀ : referenceLatticePoint 0 = 0 := by
          apply WithLp.ofLp_injective
          funext i
          exact Int.cast_zero
        rw [hz₀, add_zero]
        exact hf _ _ (fun h => hloop (Finset.prod_eq_zero (Finset.mem_univ e) h))
    have h := G.routeMomenta_eq_of_reciprocalShifts_of_lineBounds a k Z
      (fun e he => hZ ⟨e, he⟩) R hK hmargin
    intro v
    have hv := congrFun h (G.parentLine v)
    change p (G.parentLine v) + referenceLatticePoint (Z (G.parentLine v)) = _ at hv
    rw [hZ', ← hz] at hv
    exact hv
  change (∑ s, U s) = _
  by_cases htree : (∏ v : T, f (G.parentLine v) (p (G.parentLine v))) = 0
  · rw [htree]
    apply Finset.sum_eq_zero
    intro s _
    by_contra hs
    exact hs (by simp only [U, hroute s hs, htree])
  · have hchoose (v : T) :
        ∃ s, referenceShiftAt (p (G.parentLine v)) s = p (G.parentLine v) :=
      referenceShiftAt_exists_of_norm_lt_one _
        ((hf _ _ (fun h => htree (Finset.prod_eq_zero (Finset.mem_univ v) h))).trans_lt hR)
    choose s hs using hchoose
    rw [Finset.sum_eq_single s]
    · simp only [U, Φ, hs]
    · intro t _ hts
      by_contra ht
      apply hts
      funext v
      exact referenceShiftAt_injective _ ((hroute t ht v).trans (hs v).symm)
    · simp

/-- The Fourier offset phases do not affect reciprocal-image removal.
For an original Wick vertex the incident-line budget is bounded by its
complete word length. Thus one margin at degree four suffices for
these loop integrands on a neighborhood of the external test momentum
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem GaussianOccurrenceFamily.referenceWickLoopIntegrand_eq_of_localWords
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hdegree : ∀ u, (A.words u).length ≤ 4)
    (a : Fin r → ReferenceSamplingPlane) (b : Fin q → Fin 2 → ℤ)
    (f : Fin q → ReferenceSamplingPlane → ℂ)
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : 4 * R < 1)
    (hf : ∀ e p, f e p ≠ 0 → ‖p‖ ≤ R)
    (ha : ∀ u, u ≠ root → ‖a u‖ + 4 * R < 1) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
      let p := G.routeMomenta a k
      let L (e : {e : Fin q // e ∉ Set.range G.parentLine}) :=
        Complex.exp (referenceLatticeFourierPairing (k e) (b e.val)) * f e.val (k e)
      let P (v : {v : Fin r // v ≠ G.root}) :=
        Complex.exp (referenceLatticeFourierPairing (p (G.parentLine v)) (b (G.parentLine v)))
      (∏ e, L e) * (∏ v : {v : Fin r // v ≠ G.root}, P v *
        referencePeriodizedTorus (fun h => f (G.parentLine v) (WithLp.toLp 2 h))
          (fun i => (p (G.parentLine v) i : UnitAddCircle))) =
        (∏ e, L e) * ∏ v : {v : Fin r // v ≠ G.root}, P v * f (G.parentLine v) (p (G.parentLine v)) := by
  intro G k p L P
  have hcount (u : Fin r) :
      ((Finset.univ : Finset (Fin q)).filter fun e =>
        (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)).card ≤ 4 := by
    let B := (Finset.univ : Finset (Fin q)).filter (fun e =>
      (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u))
    let C := (Finset.univ : Finset (Fin q)).filter (fun e =>
      (A.blackVertex e = u ∧ A.whiteVertex (σ.symm e) ≠ u) ∨
      (A.whiteVertex (σ.symm e) = u ∧ A.blackVertex e ≠ u))
    have heq : B.card = C.card := by
      refine Finset.card_bij (fun e _ => σ e) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro e he
        simpa only [B, C, G, diracWickConnectedIncidence, Function.comp_apply,
          Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] using he
      · intro e he
        exact ⟨σ.symm e, by
          simpa only [B, C, G, diracWickConnectedIncidence, Function.comp_apply,
            Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using he,
          σ.apply_symm_apply e⟩
    exact heq.le.trans ((A.wickIncident_card_le_wordLength σ.symm u).trans (hdegree u))
  have hmargin (u : Fin r) (hu : u ≠ G.root) :
      ‖a u‖ + (((Finset.univ : Finset (Fin q)).filter fun e =>
        (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)).card : ℝ) * R < 1 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount u) hR₀) _).trans_lt
      (ha u hu)
  have h := G.periodizedTreeProduct_eq_of_lineBounds a k f R (by linarith) hf (fun u hu => by
    convert hmargin u hu using 3
    congr!)
  have h' :
      ((∏ e : {e : Fin q // e ∉ Set.range G.parentLine}, f e.val (k e)) *
        ∏ v : {v : Fin r // v ≠ G.root},
          referencePeriodizedTorus (fun t => f (G.parentLine v) (WithLp.toLp 2 t))
            (fun i => (p (G.parentLine v) i : UnitAddCircle))) =
      (∏ e : {e : Fin q // e ∉ Set.range G.parentLine}, f e.val (k e)) *
        ∏ v : {v : Fin r // v ≠ G.root}, f (G.parentLine v) (p (G.parentLine v)) := by
    convert h using 3 <;> congr!
  simp only [L, Finset.prod_mul_distrib]
  convert congrArg
    (fun c : ℂ => ((∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
      Complex.exp (referenceLatticeFourierPairing (k e) (b e.val))) *
      ∏ v : {v : Fin r // v ≠ G.root}, P v) * c) h' using 1 <;> ring

end TiltedIsing.Impl.RG
