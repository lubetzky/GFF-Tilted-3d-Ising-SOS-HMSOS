-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedOutputFibre
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTailProjection
import Mathlib.Tactic

/-! # The planar projection phase in the physical ultraviolet coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- The exterior coefficient of the projected word in increasing physical
order. A repeated projected generator gives zero, as in the exterior
projection of the actual first integration. -/
@[expose] noncomputable def hmsosSampledUVProjectedOrderingSign [LinearOrder FieldOccurrence]
    {d : ℕ} (project : FieldOccurrence → Fin (2 * d)) (S : Finset FieldOccurrence) : ℂ :=
  (monomialBasis d).coord (S.image project) (ExteriorAlgebra.ιMulti ℂ S.card
    (fun j => Pi.single (project (S.orderEmbOfFin rfl j)) 1))

/-- Move between any enumeration of the absolute output support and its
physical order. Both factors are complex exterior coordinates, so this
identity applies before taking the fibre sums or absolute values. -/
theorem hmsosSampledUVProjectedOrderingSign_eq_of_enumeration [LinearOrder FieldOccurrence]
    {d n : ℕ} (project : FieldOccurrence → Fin (2 * d)) (v : Fin n → FieldOccurrence)
    (hv : Function.Injective v) :
    let S := Finset.univ.image v
    hmsosSampledUVProjectedOrderingSign project S =
      initialEndpoint_orderingSign v * (monomialBasis d).coord (S.image project)
        (ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (project (v j)) 1)) := by
  intro S
  let L : (FieldOccurrence →₀ ℂ) →ₗ[ℂ] GeneratorSpace d :=
    (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)).constr ℂ
      (fun x => Pi.single (project x) 1)
  have hL (x : FieldOccurrence) :
      L ((Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)) x) =
        Pi.single (project x) 1 :=
    Module.Basis.constr_basis _ _ _ _
  have hword : ExteriorAlgebra.map L (initialEndpoint_word v) =
      ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (project (v j)) 1) := by
    rw [initialEndpoint_word, ExteriorAlgebra.map_apply_ιMulti]
    apply congrArg (ExteriorAlgebra.ιMulti ℂ n)
    funext j
    exact hL (v j)
  have hbasis : ExteriorAlgebra.map L (initialEndpoint_exteriorBasis S) =
      ExteriorAlgebra.ιMulti ℂ S.card (fun j => Pi.single (project (S.orderEmbOfFin rfl j)) 1) := by
    rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _
      (rfl : S.card = S.card), ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.map_apply_ιMulti]
    have he : Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) = S.orderEmbOfFin rfl := by
      apply Finset.orderEmbOfFin_unique'
      intro j
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) _).mp ⟨j, rfl⟩
    rw [he]
    apply congrArg (ExteriorAlgebra.ιMulti ℂ S.card)
    funext j
    exact hL (S.orderEmbOfFin rfl j)
  have h := congrArg (fun P => (monomialBasis d).coord (S.image project) (ExteriorAlgebra.map L P))
    (initialEndpoint_word_eq_signedBasis v hv)
  change (monomialBasis d).coord (S.image project) (ExteriorAlgebra.map L (initialEndpoint_word v)) =
    (monomialBasis d).coord (S.image project)
      (ExteriorAlgebra.map L (initialEndpoint_orderingSign v • initialEndpoint_exteriorBasis S)) at h
  rw [hword, map_smul, hbasis, map_smul, smul_eq_mul] at h
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v hv
  have hsquare : initialEndpoint_orderingSign v * initialEndpoint_orderingSign v = 1 := by
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with hsign | hsign <;> simp [hsign]
  rw [h, ← mul_assoc, hsquare, one_mul]
  rfl

/-- Periodize each physical output with its inverse local gauge, the
exterior sign of the projected support, and the outgoing leg radius.
The degree test discards precisely the exterior collisions. -/
@[expose] noncomputable def hmsosSampledUVPlanarProjectionPhase [LinearOrder FieldOccurrence]
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (r : ℝ) (S : Finset FieldOccurrence) : ℂ :=
  let project := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex
  if S.card = (S.image project).card then
    (r : ℂ) ^ S.card * (∏ x ∈ S, (torusFirstStepImageVertexPhase y
      (hmsosSampledUVOutputVertex x))⁻¹) * hmsosSampledUVProjectedOrderingSign project S
  else 0

/-- The signed projection has modulus at most one at a leg radius of
at most one. This is the phase bound required by the two planar tails
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarProjectionPhase_norm_le [LinearOrder FieldOccurrence]
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) {r : ℝ} (hr : |r| ≤ 1) (S : Finset FieldOccurrence) :
    ‖hmsosSampledUVPlanarProjectionPhase out y r S‖ ≤ 1 := by
  let project := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex
  change ‖if S.card = (S.image project).card then
      (r : ℂ) ^ S.card * (∏ x ∈ S, (torusFirstStepImageVertexPhase y
        (hmsosSampledUVOutputVertex x))⁻¹) * hmsosSampledUVProjectedOrderingSign project S
      else 0‖ ≤ 1
  split
  · rename_i hcard
    have hi := Finset.card_image_iff.mp hcard.symm
    let v (j : Fin S.card) := project (S.orderEmbOfFin rfl j)
    have hv : Function.Injective v := by
      intro i j h
      exact (S.orderEmbOfFin rfl).injective
        (hi (S.orderEmbOfFin_mem rfl i) (S.orderEmbOfFin_mem rfl j) h)
    have hImage : (Finset.univ.image v) = S.image project := by
      change Finset.univ.image (project ∘ S.orderEmbOfFin rfl) = S.image project
      rw [← Finset.image_image]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change x ∈ Set.range (S.orderEmbOfFin rfl) ↔ x ∈ S
      rw [Finset.range_orderEmbOfFin]
      rfl
    have hs := monomialCoord_word_sq v hv
    rw [hImage] at hs
    change (hmsosSampledUVProjectedOrderingSign project S) ^ 2 = 1 at hs
    have hsNorm : ‖hmsosSampledUVProjectedOrderingSign project S‖ = 1 := by
      have h := congrArg norm hs
      rw [norm_pow, norm_one] at h
      nlinarith [norm_nonneg (hmsosSampledUVProjectedOrderingSign project S)]
    rw [norm_mul, hsNorm, mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod,
      Finset.prod_eq_one]
    · rw [mul_one]
      exact pow_le_one₀ (abs_nonneg r) hr
    · intro x _
      rw [norm_inv, torusFirstStepImageVertexPhase, norm_mul, torusFirstStepLocalGauge_norm, mul_one]
      cases (hmsosSampledUVOutputVertex x).2 <;> simp [torusFirstStepImageColourSign, *]
  · simp

/-- In the ordered chart of an absolute lift, the inverse local gauges
remove the quotient vertex phases. The remaining factors are exactly the
boundary characters, the exterior ordering signs and the leg-radius power. -/
theorem hmsosSampledUVPlanarProjectionPhase_at_lift [LinearOrder FieldOccurrence]
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (r : ℝ) (o : Fin n → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (δ : Fin n → rgPeriodLattice T.basis) :
    let v (j : Fin n) := torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let ix := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let S := Finset.univ.image v
    (∏ j, torusFirstStepImageVertexPhase y (o j)) *
        hmsosSampledUVPlanarProjectionPhase out y r S =
      (r : ℂ) ^ n * (∏ j, torusFirstStepImageBoundaryCharacter T y (o j).2 (δ j)) *
        (initialEndpoint_orderingSign v * (monomialBasis d).coord (Finset.univ.image ix)
          (ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (ix j) 1))) := by
  intro v ix S
  let u (j : Fin n) : HexVertex := ((o j).1 + (δ j).val, (o j).2)
  let project := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex
  have hq (j : Fin n) : quotientHex (rgPeriodLattice T.basis) (u j) =
      quotientHex (rgPeriodLattice T.basis) (o j) := by
    apply (quotientHex_eq_iff _ _ _).mpr
    simpa only [u, add_sub_cancel_left] using And.intro (δ j).property
      (rfl : (o j).2 = (o j).2)
  have hproj : project ∘ v = ix := by
    funext j
    change out.symm (quotientHex (rgPeriodLattice T.basis)
      (hmsosSampledUVOutputVertex (torusFirstStepImageOutputOccurrence (u j)))) =
      out.symm (quotientHex (rgPeriodLattice T.basis) (o j))
    rw [hmsosSampledUVOutputVertex_occurrence, hq]
  have hix : Function.Injective ix := out.symm.injective.comp ho
  have hv : Function.Injective v := Function.Injective.of_comp (hproj.symm ▸ hix)
  have himage : S.image project = Finset.univ.image ix := by
    change (Finset.univ.image v).image project = _
    rw [Finset.image_image, hproj]
  have hS : S.card = n := by
    change (Finset.univ.image v).card = _
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hdegree : S.card = (S.image project).card := by
    rw [hS, himage, Finset.card_image_of_injective _ hix, Finset.card_univ, Fintype.card_fin]
  change _ * (if S.card = (S.image project).card then
    (r : ℂ) ^ S.card * (∏ x ∈ S, (torusFirstStepImageVertexPhase y
      (hmsosSampledUVOutputVertex x))⁻¹) * hmsosSampledUVProjectedOrderingSign project S else 0) = _
  have hsign := hmsosSampledUVProjectedOrderingSign_eq_of_enumeration project v hv
  change hmsosSampledUVProjectedOrderingSign project S = _ at hsign
  rw [ite_eq_left hdegree, hsign, hS, himage]
  have hvix (j : Fin n) : project (v j) = ix j := congrFun hproj j
  simp_rw [hvix]
  have hgauge : (∏ j, torusFirstStepImageVertexPhase y (o j)) *
      (∏ x ∈ S, (torusFirstStepImageVertexPhase y (hmsosSampledUVOutputVertex x))⁻¹) =
        ∏ j, torusFirstStepImageBoundaryCharacter T y (o j).2 (δ j) := by
    unfold S
    rw [Finset.prod_image (fun _ _ _ _ h => hv h), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change torusFirstStepImageVertexPhase y (o j) *
      (torusFirstStepImageVertexPhase y (hmsosSampledUVOutputVertex
        (torusFirstStepImageOutputOccurrence (u j))))⁻¹ = _
    rw [hmsosSampledUVOutputVertex_occurrence]
    have hphase : torusFirstStepImageVertexPhase y (u j) *
        torusFirstStepImageBoundaryCharacter T y (o j).2 (δ j) =
      torusFirstStepImageVertexPhase y (o j) := by
      unfold torusFirstStepImageVertexPhase
      rw [mul_assoc]
      exact congrArg (torusFirstStepImageColourSign (o j).2 * ·)
        (torusFirstStepLocalGauge_add_period T y (o j).1 (o j).2 (δ j))
    have hne : torusFirstStepImageVertexPhase y (u j) ≠ 0 := by
      unfold torusFirstStepImageVertexPhase
      refine mul_ne_zero ?_ (torusFirstStepLocalGauge_ne_zero _ _)
      cases (u j).2 <;> simp [torusFirstStepImageColourSign, *]
    rw [← hphase, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  linear_combination
    ((r : ℂ) ^ n * (initialEndpoint_orderingSign v * (monomialBasis d).coord (Finset.univ.image ix)
      (ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (ix j) 1)))) * hgauge

/-- Turn the signed principal-history identity in its ordered chart into
the equality of coefficients used by the physical projected planar row.
Only unit exterior and vertex phases are canceled. -/
theorem hmsosSampledUVPlanarProjectionPhase_mul_eq_of_signedHistory [LinearOrder FieldOccurrence]
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (r : ℝ) (o : Fin n → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (δ : Fin n → rgPeriodLattice T.basis) (planar principal : ℂ) :
    let v (j : Fin n) := torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let ix := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let S := Finset.univ.image v
    let g := ∏ j, torusFirstStepImageVertexPhase y (o j)
    let c := (monomialBasis d).coord (Finset.univ.image ix)
      (ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (ix j) 1))
    let χ := ∏ j, torusFirstStepImageBoundaryCharacter T y (o j).2 (δ j)
    g * c * principal = (r : ℂ) ^ n * χ * initialEndpoint_orderingSign v * planar →
    hmsosSampledUVPlanarProjectionPhase out y r S * planar = principal := by
  intro v ix S g c χ h
  have hg : g ≠ 0 := by
    unfold g
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold torusFirstStepImageVertexPhase
    refine mul_ne_zero ?_ (torusFirstStepLocalGauge_ne_zero _ _)
    cases (o j).2 <;> simp [torusFirstStepImageColourSign, *]
  have hc : c * c = 1 := by
    rw [← pow_two]
    exact monomialCoord_word_sq ix (out.symm.injective.comp ho)
  have hp : g * hmsosSampledUVPlanarProjectionPhase out y r S =
      (r : ℂ) ^ n * χ * (initialEndpoint_orderingSign v * c) :=
    hmsosSampledUVPlanarProjectionPhase_at_lift out y r o ho δ
  apply mul_left_cancel₀ hg
  rw [← mul_assoc, hp]
  calc
    _ = c * ((r : ℂ) ^ n * χ * initialEndpoint_orderingSign v * planar) := by ring
    _ = c * (g * c * principal) := congrArg (c * ·) h.symm
    _ = g * (c * c) * principal := by ring
    _ = _ := by rw [hc, mul_one]

/-- The degree-preserving planar projection is the physical output
fibre at the chosen quotient support. Terms outside the physical
two-colour carrier vanish in the first-step source summand. -/
theorem hmsosSampledUVProjectedPlanarRow_eq_physicalFibre
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Fin n → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (row phase : Finset FieldOccurrence → ℂ)
    (hzero : ∀ S, ¬ FirstTreePhysicalSupport S → row S = 0) :
    let Γ := rgPeriodLattice T.basis
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex)
    let U := Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)
    let O := {S : Finset FieldOccurrence //
      FirstTreePhysicalSupport S ∧ S.card = n ∧
        S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
          Finset.univ.image (quotientHex Γ ∘ o)}
    (∑' S : project ⁻¹' {U},
      if S.val.card = (project S.val).card then phase S.val * row S.val else 0) =
      ∑' S : O, phase S.val * row S.val := by
  intro Γ project U O
  have hU : U.card = n := by
    change (Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)).card = n
    rw [Finset.card_image_of_injective _ (out.symm.injective.comp ho),
      Finset.card_univ, Fintype.card_fin]
  have hp (S : Finset FieldOccurrence) : project S = U ↔
      S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
        Finset.univ.image (quotientHex Γ ∘ o) := by
    change S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
      Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o) ↔ _
    simp only [Finset.image_comp (g := out.symm), (Finset.image_injective out.symm.injective).eq_iff]
  let physical : Set (Finset FieldOccurrence) :=
    {S | FirstTreePhysicalSupport S ∧ S.card = n ∧
      S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
        Finset.univ.image (quotientHex Γ ∘ o)}
  change _ = ∑' S : physical, phase S.val * row S.val
  rw [tsum_subtype (project ⁻¹' {U})
      (fun S => if S.card = (project S).card then phase S * row S else 0),
    tsum_subtype physical (fun S => phase S * row S)]
  apply tsum_congr
  intro S
  by_cases hpS : project S = U
  · have hmem : S ∈ project ⁻¹' ({U} : Set (Finset (Fin (2 * d)))) := hpS
    rw [Set.indicator_of_mem hmem, hpS, hU]
    by_cases hS : FirstTreePhysicalSupport S
    · by_cases hs : S.card = n
      · have hphys : S ∈ physical := ⟨hS, hs, (hp S).1 hpS⟩
        rw [ite_eq_left hs, Set.indicator_of_mem hphys]
      · rw [ite_eq_right hs,
          Set.indicator_of_notMem (show S ∉ physical from fun h => hs h.2.1)]
    · rw [Set.indicator_of_notMem (show S ∉ physical from fun h => hS h.1),
        hzero S hS, mul_zero, ite_self]
  · have hmem : S ∉ project ⁻¹' ({U} : Set (Finset (Fin (2 * d)))) := hpS
    rw [Set.indicator_of_notMem hmem,
      Set.indicator_of_notMem (show S ∉ physical from fun h => hpS ((hp S).2 h.2.2))]

/-- A finite degree-weighted mass of the entire planar row makes the
joint input/output fibre absolutely summable. In particular, the
regular history expansion can use the same raw mass that supplies the
omitted-planar and collision estimates. -/
theorem hmsosSampledUVPhysicalFibre_summable_of_absoluteMass
    {I J : Type*} (inputs : I ↪ J)
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Fin n → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (row : J → Finset FieldOccurrence → ℂ) (phase : Finset FieldOccurrence → ℂ)
    (hphase : ∀ S, ‖phase S‖ ≤ 1) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hmass : (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤ B) :
    let Γ := rgPeriodLattice T.basis
    let O := {S : Finset FieldOccurrence //
      FirstTreePhysicalSupport S ∧ S.card = n ∧
        S.image (quotientHex Γ ∘ hmsosSampledUVOutputVertex) =
          Finset.univ.image (quotientHex Γ ∘ o)}
    Summable (fun j : I × O => ‖phase j.2.val * row (inputs j.1) j.2.val‖) := by
  intro Γ O
  let project (S : Finset FieldOccurrence) :=
    S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex)
  let U := Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)
  have hU : U.card = n := by
    change (Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o)).card = n
    rw [Finset.card_image_of_injective _ (out.symm.injective.comp ho),
      Finset.card_univ, Fintype.card_fin]
  have hproj (S : O) : project S.val = U := by
    dsimp only [project, U]
    simp only [Finset.image_comp (g := out.symm), S.property.2.2]
  let key (p : J × Finset FieldOccurrence) := project p.2
  let e (j : I × O) : key ⁻¹' {U} := ⟨(inputs j.1, j.2.val), hproj j.2⟩
  have he : Function.Injective e := by
    intro x y h
    apply Prod.ext
    · exact inputs.injective (congrArg (Prod.fst ∘ Subtype.val) h)
    · exact Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)
  have hs := (hmsosSampledUVPlanarTail_projectedMass_le project Finset.card row
    (fun _ => phase) (fun _ => hphase) hq hB hmass).1 U
  refine (hs.comp_injective he).congr ?_
  intro j
  change ‖if j.2.val.card = (project j.2.val).card then
    phase j.2.val * row (inputs j.1) j.2.val else 0‖ = _
  rw [hproj, hU, ite_eq_left j.2.property.2.1]

end TiltedIsing.Impl.Transfer

end
