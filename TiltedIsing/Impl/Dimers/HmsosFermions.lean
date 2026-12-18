-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.DirectFermionIdentity
public import TiltedIsing.Impl.Dimers.HmsosPlanarLift
public import TiltedIsing.Impl.Lozenge.GeometryMixedEnvelopes

/-!
# HMSOS coefficients in the finite-window fermion identity

The coefficient adapter and the two source-law branches of
Corollary 4.9 [`prop:hmsos-fermions`]. The adapter takes the `toReal`
image of the actual restricted mixed coefficient from `eq:mixed-coefficient`; its finiteness and
faithful `ENNReal.ofReal` reconstruction are proved under the thin/fat envelope bounds.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris Filter Topology

/-- The finite Berezin, Taylor, gauge and fixed-count source clauses used by
`prop:hmsos-fermions`, specialized below to the actual HMSOS coefficient maps. -/
def HmsosPatternAlgebraSourceProperty {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ) : Prop :=
    (bipartitePatternBerezinIntegral c K A = bipartitePatternMatchingSum c K A) ∧
    (∀ (θ : ℂ) (hphase : CommonBipartiteKasteleynPhase G K θ)
        (hK : (bipartiteSourceKernel G K 0).det ≠ 0),
      bipartiteFreeExpectation K (fun M => bipartitePatternPolynomial c M *
        Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel G K 0) hK
        (bipartiteSourceInteractionExponential c K A)) ∧
    (∀ (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ), 0 ≤ ρ →
      bipartiteAbsoluteTaylorFactor P.1 F₀ ρ = Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ))) ∧
    (∀ (P : BipartitePattern G) (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
        (if v ∈ bipartiteEdgeSupport P.1 then Complex.exp t else 1) •
          bipartitePatternGrassmannMonomial K A P) ∧
    (∀ (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternBerezinIntegral c K (shiftBipartiteSources A v t) =
        Complex.exp t * bipartitePatternBerezinIntegral c K A) ∧
    (∀ (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      (bipartitePatternCountPolynomial c K A count).coeff k =
          bipartitePatternMatchingCount c K A count k ∧
        (bipartitePatternCountPolynomial c K (shiftBipartiteSources A v t) count).coeff k =
          Complex.exp t * (bipartitePatternCountPolynomial c K A count).coeff k) ∧
    (∀ (P : BipartitePattern G) (F : Finset (Fin n × Fin n)) (ρ : ℝ),
      0 ≤ ρ → (∀ e ∈ P.1 ∩ F, ‖A e‖ ≤ ρ) →
      (∀ e ∈ P.1, e ∉ F → A e = 0) →
      ‖c P * ∏ e ∈ P.1, K e * Complex.exp (A e)‖ ≤
        ‖c P * ∏ e ∈ P.1, K e‖ *
          Real.exp (ρ * ((P.1 ∩ F).card : ℝ)))

/-- Each labelled interaction coefficient is entire in the finite edge sources: its source
dependence is a finite product of ordinary exponentials (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosPatternSourceWeight_entire {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) (K : Fin n × Fin n → ℂ) :
    Differentiable ℂ (fun A : Fin n × Fin n → ℂ =>
      ∏ e ∈ P.1, bipartiteSourceWeight K A e) := by
  classical
  unfold bipartiteSourceWeight
  fun_prop

/-- Multiplication by the actual mixed coefficient preserves entire source dependence of a
labelled pattern monomial (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosActualPatternSourceWeight_entire {n : ℕ} {G : FiniteBipartiteGraph n}
    (c : BipartitePattern G → ℂ) (P : BipartitePattern G)
    (K : Fin n × Fin n → ℂ) :
    Differentiable ℂ (fun A : Fin n × Fin n → ℂ =>
      c P * ∏ e ∈ P.1, bipartiteSourceWeight K A e) := by
  have h := hmsosPatternSourceWeight_entire P K
  simpa only [Pi.mul_apply] using h.const_mul (c P)

/-- Source polydiscs enlarge the norm of each actual labelled coefficient by exactly the
Taylor factor on the edges shared by the pattern and source set (§4 [`sec:model-grassmann`]). -/
theorem hmsosPatternSourceCoefficient_norm_le {n : ℕ} {G : FiniteBipartiteGraph n}
    (c : BipartitePattern G → ℂ) (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) (F : Finset (Fin n × Fin n)) (ρ : ℝ)
    (hA : ∀ e ∈ P.1 ∩ F, ‖A e‖ ≤ ρ)
    (hzero : ∀ e ∈ P.1, e ∉ F → A e = 0) :
    ‖c P * ∏ e ∈ P.1, K e * Complex.exp (A e)‖ ≤
      ‖c P * ∏ e ∈ P.1, K e‖ *
        Real.exp (ρ * ((P.1 ∩ F).card : ℝ)) := by
  classical
  have hprod : (∏ e ∈ P.1, K e * Complex.exp (A e)) =
      (∏ e ∈ P.1, K e) * (∏ e ∈ P.1, Complex.exp (A e)) :=
    Finset.prod_mul_distrib
  have hsource := bipartitePatternSource_norm_le P.1 F A ρ hA hzero
  calc
    ‖c P * ∏ e ∈ P.1, K e * Complex.exp (A e)‖ =
        ‖c P * ∏ e ∈ P.1, K e‖ *
          ‖∏ e ∈ P.1, Complex.exp (A e)‖ := by
      rw [hprod, norm_mul, norm_mul, norm_mul]
      ring
    _ ≤ ‖c P * ∏ e ∈ P.1, K e‖ *
          Real.exp (ρ * ((P.1 ∩ F).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsource (norm_nonneg _)

/-- The source-set Taylor factor is bounded by the smaller of the pattern and source-set
cardinalities (§4 [`sec:model-grassmann`]). -/
theorem hmsosPatternTaylorFactor_le_min {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    bipartiteAbsoluteTaylorFactor P.1 F₀ ρ ≤
      Real.exp (ρ * (min P.1.card F₀.card : ℝ)) := by
  rw [bipartiteAbsoluteTaylorFactor_eq P.1 F₀ ρ hρ]
  apply Real.exp_le_exp.mpr
  have hc : (P.1 ∩ F₀).card ≤ min P.1.card F₀.card := by
    exact Nat.le_min.mpr ⟨Finset.card_mono Finset.inter_subset_left,
      Finset.card_mono Finset.inter_subset_right⟩
  have hc' : ((P.1 ∩ F₀).card : ℝ) ≤ (min P.1.card F₀.card : ℝ) := by
    exact_mod_cast hc
  exact mul_le_mul_of_nonneg_left hc' hρ

/-- The actual honeycomb edge pattern represented by an edge set in a finite window.  The
source coefficient is `restrictedMixedCoefficient` of this edge set, not an independent
coefficient family (Corollary 4.9 [`prop:hmsos-fermions`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] def hmsosWindowEdgePattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : Finset (WindowEdge G)) :
    Finset (HexVertex × HexVertex) :=
  P.image fun e => (blackVertex (b e.1.1), whiteVertex (u e.1.2))

/-- The physical edge image of a finite bipartite pattern in a honeycomb region. -/
@[expose] def hmsosRegionPhysicalPattern
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (P : BipartitePattern E.graph) :
    Finset (HexVertex × HexVertex) :=
  P.1.image fun e => ((E.black e.1).1, (E.white e.2).1)

/-- The source coefficient on a finite honeycomb pattern, made independent of a chosen
reference tiling by `lem:mixed-locality` (the proof of Lemma 3.11 [`lem:mixed-locality`]; Corollary 4.9 [`prop:hmsos-fermions`]). A coefficient is
computed in any reference containing the connected pattern; it is zero when the pattern is
not a connected patch of any reference. -/
noncomputable def hmsosIntrinsicRestrictedMixedCoefficient (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (P : Finset (HexVertex × HexVertex)) : ENNReal := by
  classical
  exact if hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected then
    if hcomplete : ∃ ψ : PlanarFootprintReference, (P : Set _) ⊆ ψ.tiling then
      let ψ := Classical.choose hcomplete
      restrictedMixedCoefficient ψ β hR (footprintAvailable ψ r) P
    else 0
  else 0

/-- Defect availability for the geometric window in `prop:hmsos-fermions`: it is determined by
the entire enlarged pattern, and therefore retains the complete reference footprint contained in
that enlargement (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] def hmsosEnlargementWindowAvailable (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex)) :
    Set (Finset Square) :=
  {D | enlargedPattern φ β hR D ⊆ Ω}

/-- The reference footprint is always retained by the enlarged-pattern window test. -/
theorem hmsosEnlargementWindowAvailable_footprint
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω : Finset (HexVertex × HexVertex)) (D : Finset Square)
    (hD : D ∈ hmsosEnlargementWindowAvailable φ β hR Ω) :
    footprintStackPattern φ.spin D ⊆ Ω := by
  exact (footprintStackPattern_subset_enlargedPatternAtScales φ
      (historyBudget β) (historyLength β) (historyRadius β) hR D).trans hD

/-- The common mixed coefficient with the source's enlarged-pattern window restriction. The
available set is tested on `enlargedPattern`, rather than on the projected footprint
(Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosWindowRestrictedMixedCoefficient (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  restrictedMixedCoefficient φ β hR (hmsosEnlargementWindowAvailable φ β hR Ω) P

/-- For a pattern already contained in the window, restricting each defect by its enlarged
pattern leaves its mixed coefficient unchanged: each summand's enlarged-pattern union is exactly
the target pattern (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosWindowRestrictedMixedCoefficient_eq_mixedCoefficient
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω P : Finset (HexVertex × HexVertex)) (hP : P ⊆ Ω) :
    hmsosWindowRestrictedMixedCoefficient φ β hR Ω P = mixedCoefficient φ β hR P := by
  classical
  unfold hmsosWindowRestrictedMixedCoefficient restrictedMixedCoefficient mixedCoefficient
  apply tsum_congr
  intro F
  by_cases hF : IsPlanarMixedSummand φ β hR P F
  · have havailable : ∀ D ∈ F, D ∈ hmsosEnlargementWindowAvailable φ β hR Ω := by
      intro D hD
      change enlargedPattern φ β hR D ⊆ Ω
      intro e he
      apply hP
      rw [← hF.2.2.2.2]
      exact Finset.mem_biUnion.mpr ⟨D, hD, he⟩
    rw [if_pos ⟨hF, havailable⟩, if_pos hF]
  · simp [hF]

/-- Locality identifies the intrinsic coefficient with its value in any reference containing
the connected pattern. -/
theorem hmsosIntrinsicRestrictedMixedCoefficient_eq
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop) (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    hmsosIntrinsicRestrictedMixedCoefficient β hR r P =
      restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P := by
  classical
  unfold hmsosIntrinsicRestrictedMixedCoefficient
  rw [dif_pos hconn, dif_pos ⟨φ, hP⟩]
  have hcomplete : ∃ ψ : PlanarFootprintReference, (P : Set _) ⊆ ψ.tiling := ⟨φ, hP⟩
  have hψ : (P : Set _) ⊆ (Classical.choose hcomplete).tiling :=
    Classical.choose_spec hcomplete
  exact restrictedMixedCoefficient_locality (Classical.choose hcomplete) φ β hR P
    hψ hP hconn r

/-- The complex coefficient of an enumerated finite-region pattern, obtained from the intrinsic
available-support mixed coefficient (Corollary 4.9 [`prop:hmsos-fermions`]). Locality makes the value independent of
the displayed reference `φ`; the coefficient estimates below establish finiteness before use. -/
noncomputable def hmsosRegionPatternCoefficient {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern E.graph) : ℂ := by
  classical
  let Q := hmsosRegionPhysicalPattern E P
  exact if hQ : (Q : Set _) ⊆ φ.tiling then
    if hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected then
      Complex.ofReal (restrictedMixedCoefficient φ β hR (footprintAvailable φ r) Q).toReal
    else 0
  else Complex.ofReal (hmsosIntrinsicRestrictedMixedCoefficient β hR r Q).toReal

/-- The adapter's displayed reference is only a local computation device: locality proves the
resulting source coefficient is exactly the intrinsic coefficient, including zero values for
disconnected or non-extendable patterns. -/
theorem hmsosRegionPatternCoefficient_eq_intrinsic
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern E.graph) :
    hmsosRegionPatternCoefficient E φ β hR r P =
      Complex.ofReal (hmsosIntrinsicRestrictedMixedCoefficient β hR r
        (hmsosRegionPhysicalPattern E P)).toReal := by
  classical
  let Q := hmsosRegionPhysicalPattern E P
  by_cases hQ : (Q : Set _) ⊆ φ.tiling
  · by_cases hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected
    · have heq := hmsosIntrinsicRestrictedMixedCoefficient_eq φ β hR r Q hQ hconn
      simpa [hmsosRegionPatternCoefficient, Q, hQ, hconn] using
        congrArg (fun x : ENNReal => (x.toReal : ℂ)) heq.symm
    · have hzero : restrictedMixedCoefficient φ β hR (footprintAvailable φ r) Q = 0 :=
        restrictedMixedCoefficient_eq_zero_of_not_pattern φ β hR
          (footprintAvailable φ r) Q (by simpa [hconn])
      simp [hmsosRegionPatternCoefficient, Q, hQ, hconn,
        hmsosIntrinsicRestrictedMixedCoefficient, hzero]
  · simp [hmsosRegionPatternCoefficient, Q, hQ]

/-- The physical edge set represented by an auxiliary complete-window pattern. -/
@[expose] noncomputable def hmsosAuxPhysicalEdges {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern (completeWindowGraph (n + n))) : Finset (WindowEdge G) := by
  classical
  exact Finset.univ.filter fun e => augmentedWindowEdge e.1 ∈ P.1

/-- The complex coefficient for an infinite-volume window pattern. Auxiliary edges have
coefficient zero; every physical pattern receives the intrinsic restricted mixed coefficient
on its embedded honeycomb edges (Corollary 4.9 [`prop:hmsos-fermions`]). -/
noncomputable def hmsosAuxWindowPatternCoefficient {n : ℕ}
    (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern (completeWindowGraph (n + n))) : ℂ := by
  classical
  let Q := hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P)
  exact if hphys : IsPhysicalWindowPattern G P then
    if hQ : (Q : Set _) ⊆ φ.tiling then
      if hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected then
        Complex.ofReal (restrictedMixedCoefficient φ β hR (footprintAvailable φ r) Q).toReal
      else 0
    else Complex.ofReal (hmsosIntrinsicRestrictedMixedCoefficient β hR r Q).toReal
  else 0

/-- The source interaction is supported on the physical graph window. -/
theorem hmsosAuxWindowPatternCoefficient_supported {n : ℕ}
    (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop) :
    WindowSupportedCoefficients G (hmsosAuxWindowPatternCoefficient G b u φ β hR r) := by
  classical
  intro P hP
  by_cases hphys : IsPhysicalWindowPattern G P
  · exact False.elim (hP hphys)
  · simp [hmsosAuxWindowPatternCoefficient, hphys]

/-- The infinite-volume coefficient family with the source's geometric window restriction. The
test is on the full enlarged pattern of the physical edge image (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosAuxWindowPatternCoefficientOnWindow {n : ℕ}
    (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern (completeWindowGraph (n + n))) : ℂ :=
  if hΩ : hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P) ⊆ Ω then
    hmsosAuxWindowPatternCoefficient G b u φ β hR (fun _ => True) P
  else 0

/-- The enlargement-based window restriction preserves the physical-window support of the
auxiliary interaction. -/
theorem hmsosAuxWindowPatternCoefficientOnWindow_supported {n : ℕ}
    (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω : Finset (HexVertex × HexVertex)) :
    WindowSupportedCoefficients G
      (hmsosAuxWindowPatternCoefficientOnWindow G b u φ β hR Ω) := by
  intro P hP
  have hzero := hmsosAuxWindowPatternCoefficient_supported G b u φ β hR
    (fun _ => True) P hP
  by_cases hΩ : hmsosWindowEdgePattern G b u (hmsosAuxPhysicalEdges G P) ⊆ Ω
  · simpa [hmsosAuxWindowPatternCoefficientOnWindow, hΩ] using hzero
  · simp [hmsosAuxWindowPatternCoefficientOnWindow, hΩ]

/-- The black fields in a bipartite pattern.  This is a labelled set, so the field-count
conversion does not forget the black/white distinction (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] def hmsosPatternBlackFields {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : Finset (Fin n) := P.1.image Prod.fst

/-- The white fields in a bipartite pattern (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] def hmsosPatternWhiteFields {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : Finset (Fin n) := P.1.image Prod.snd

/-- Every black field occurs exactly once in a partial matching pattern. -/
theorem hmsosPatternBlackFields_card {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : (hmsosPatternBlackFields P).card = P.1.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  exact P.2.2.2.1 e he f hf h

/-- Every white field occurs exactly once in a partial matching pattern. -/
theorem hmsosPatternWhiteFields_card {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : (hmsosPatternWhiteFields P).card = P.1.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  exact P.2.2.2.2 e he f hf h

/-- Source monomials are balanced: each lozenge contributes one black and one white field,
and the total number of fields is twice the lozenge count (eq. (4.6) [`eq:direct-fermion-identity`]). -/
theorem hmsosPattern_balanced_and_fieldCount {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) :
    (hmsosPatternBlackFields P).card = (hmsosPatternWhiteFields P).card ∧
      (bipartiteEdgeSupport P.1).card = 2 * P.1.card := by
  classical
  let black : Finset (Fin n ⊕ Fin n) :=
    P.1.image fun e : Fin n × Fin n => (Sum.inl e.1 : Fin n ⊕ Fin n)
  let white : Finset (Fin n ⊕ Fin n) :=
    P.1.image fun e : Fin n × Fin n => (Sum.inr e.2 : Fin n ⊕ Fin n)
  have hdis : Disjoint black white := by
    rw [Finset.disjoint_left]
    intro v hv hw
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨f, hf, h⟩
    cases h
  constructor
  · rw [hmsosPatternBlackFields_card, hmsosPatternWhiteFields_card]
  · change (black ∪ white).card = 2 * P.1.card
    rw [Finset.card_union_of_disjoint hdis]
    have hb : black.card = P.1.card := by
      apply Finset.card_image_iff.mpr
      intro e he f hf h
      exact P.2.2.2.1 e he f hf (Sum.inl.inj h)
    have hw : white.card = P.1.card := by
      apply Finset.card_image_iff.mpr
      intro e he f hf h
      exact P.2.2.2.2 e he f hf (Sum.inr.inj h)
    rw [hb, hw]
    omega

/-- The number of fermion occurrences in the labelled monomial of a finite bipartite pattern.
This is the source support cardinality `|S(P)|` (eq. (4.6) [`eq:direct-fermion-identity`]). -/
@[expose] def hmsosPatternFieldCount {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : ℕ := (bipartiteEdgeSupport P.1).card

/-- Each partial matching edge contributes two distinct fermion occurrences. -/
theorem hmsosPatternFieldCount_eq {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : hmsosPatternFieldCount P = 2 * P.1.card :=
  (hmsosPattern_balanced_and_fieldCount P).2

/-- Embedding a finite-region pattern into physical honeycomb edges preserves its lozenge
count. -/
theorem hmsosRegionPhysicalPattern_card {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (P : BipartitePattern E.graph) :
    (hmsosRegionPhysicalPattern E P).card = P.1.card := by
  classical
  unfold hmsosRegionPhysicalPattern
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  have hbval := congrArg Prod.fst h
  have hwval := congrArg Prod.snd h
  have hb : e.1 = f.1 := E.black.injective (Subtype.ext hbval)
  have hw : e.2 = f.2 := E.white.injective (Subtype.ext hwval)
  exact Prod.ext hb hw

/-- Normalized liquid weights on every enumerated honeycomb edge lie in `[0,1]`; this is the
edge-factor estimate used when converting source coefficients into labelled monomials (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionEdgeWeight_bounds {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (w : LiquidHoneycombWeights)
    (e : Fin n × Fin n) (he : e ∈ E.graph.edges) :
    0 ≤ planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 ∧
      planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 ≤ 1 := by
  have ha : w.a ≤ 1 := by
    calc
      w.a ≤ max w.a (max w.b w.c) := le_max_left _ _
      _ = 1 := w.max_eq_one
  have hb : w.b ≤ 1 := by
    calc
      w.b ≤ max w.b w.c := le_max_left _ _
      _ ≤ max w.a (max w.b w.c) := le_max_of_le_right le_rfl
      _ = 1 := w.max_eq_one
  have hc : w.c ≤ 1 := by
    calc
      w.c ≤ max w.b w.c := le_max_right _ _
      _ ≤ max w.a (max w.b w.c) := le_max_of_le_right le_rfl
      _ = 1 := w.max_eq_one
  have hadj := (E.mem_graph_edges e.1 e.2).mp he
  have hbval : (E.black e.1).1 = blackVertex (E.black e.1).1.1 :=
    Prod.ext rfl (E.black e.1).2.2
  rw [hbval] at hadj
  obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
  have hcoord : (E.white e.2).1.1 = honeycombNeighborCoord (E.black e.1).1.1 i :=
    congrArg (fun v : HexVertex => v.1) hi
  rw [hcoord, planeEdgeWeight_neighbor]
  fin_cases i <;> simp [planeEdgeWeight, w.a_pos.le, w.b_pos.le, w.c_pos.le, ha, hb, hc]

/-- The product of the normalized liquid edge weights on a finite region pattern has modulus
at most one (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionPatternEdgeProduct_norm_le_one {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (w : LiquidHoneycombWeights)
    (P : BipartitePattern E.graph) :
    ‖∏ e ∈ P.1,
      (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)‖ ≤ 1 := by
  classical
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro e he
    exact norm_nonneg _
  · intro e he
    have h := hmsosRegionEdgeWeight_bounds E w e
      (P.2.2.1 he)
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

/-- The thin labelled Grassmann coefficient, including the source Kasteleyn weight product
over the pattern edges (eq. (4.6) [`eq:direct-fermion-identity`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionThinLabelledCoefficient
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph) : ℂ :=
  ((mixedThinCoefficient φ β hR (hmsosRegionPhysicalPattern E P)).toReal : ℂ) *
    ∏ e ∈ P.1,
      (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)

/-- The fat labelled Grassmann coefficient, including the source Kasteleyn weight product
over the pattern edges (eq. (4.6) [`eq:direct-fermion-identity`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionFatLabelledCoefficient
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph) : ℂ :=
  ((mixedFatCoefficient φ β hR (hmsosRegionPhysicalPattern E P)).toReal : ℂ) *
    ∏ e ∈ P.1,
      (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)

/-- The planar thin coefficient estimate in the fermion field-count convention of
`|S(P)| = 2|P|` (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosThinCoefficient_fieldCount
    (φ : PlanarFootprintReference) (β c : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling)
    (hthin : mixedThinCoefficient φ β hR P ≤
      ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card))) :
    (mixedThinCoefficient φ β hR P).toReal ≤
      Real.exp ((-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.card : ℕ) : ℝ)) := by
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hthin
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at hreal
  have hexp : (-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.card : ℕ) : ℝ) =
      -c * β ^ (2 / 5 : ℝ) * (P.card : ℝ) := by
    push_cast
    ring
  rw [hexp]
  exact hreal

/-- The planar fat coefficient estimate in the fermion field-count convention of
`|S(P)| = 2|P|` (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosFatCoefficient_fieldCount
    (φ : PlanarFootprintReference) (β C ε : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling)
    (hfat : mixedFatCoefficient φ β hR P ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)))
    (hrate : C * Real.exp (-β / 64) ≤ 2 * ε) :
    (mixedFatCoefficient φ β hR P).toReal ≤
      Real.exp (ε * ((2 * P.card : ℕ) : ℝ)) := by
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at hreal
  apply hreal.trans
  apply Real.exp_le_exp.mpr
  calc
    C * Real.exp (-β / 64) * (P.card : ℝ) ≤
        (2 * ε) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
    _ = ε * ((2 * P.card : ℕ) : ℝ) := by push_cast; ring

/-- The labelled thin coefficient inherits the converted field-count bound because the product
of liquid Kasteleyn weights has modulus at most one. -/
theorem hmsosRegionThinLabelledCoefficient_norm_le
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (φ : PlanarFootprintReference) (β c : ℝ) (hR : 2 ≤ historyRadius β)
    (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph)
    (hP : (hmsosRegionPhysicalPattern E P : Set _) ⊆ φ.tiling)
    (hthin : mixedThinCoefficient φ β hR (hmsosRegionPhysicalPattern E P) ≤
      ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) *
        (hmsosRegionPhysicalPattern E P).card))) :
    ‖hmsosRegionThinLabelledCoefficient E φ β hR w P‖ ≤
      Real.exp ((-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.1.card : ℕ) : ℝ)) := by
  have hcoef := hmsosThinCoefficient_fieldCount φ β c hR
    (hmsosRegionPhysicalPattern E P) hP hthin
  rw [hmsosRegionPhysicalPattern_card E P] at hcoef
  have hweight := hmsosRegionPatternEdgeProduct_norm_le_one E w P
  rw [hmsosRegionThinLabelledCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ Real.exp ((-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.1.card : ℕ) : ℝ)) * 1 :=
      mul_le_mul hcoef hweight (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _

/-- The labelled fat coefficient inherits the converted field-count bound because the product
of liquid Kasteleyn weights has modulus at most one. -/
theorem hmsosRegionFatLabelledCoefficient_norm_le
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (φ : PlanarFootprintReference) (β C ε : ℝ) (hR : 2 ≤ historyRadius β)
    (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph)
    (hP : (hmsosRegionPhysicalPattern E P : Set _) ⊆ φ.tiling)
    (hfat : mixedFatCoefficient φ β hR (hmsosRegionPhysicalPattern E P) ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
        (hmsosRegionPhysicalPattern E P).card)))
    (hrate : C * Real.exp (-β / 64) ≤ 2 * ε) :
    ‖hmsosRegionFatLabelledCoefficient E φ β hR w P‖ ≤
      Real.exp (ε * ((2 * P.1.card : ℕ) : ℝ)) := by
  have hcoef := hmsosFatCoefficient_fieldCount φ β C ε hR
    (hmsosRegionPhysicalPattern E P) hP hfat hrate
  rw [hmsosRegionPhysicalPattern_card E P] at hcoef
  have hweight := hmsosRegionPatternEdgeProduct_norm_le_one E w P
  rw [hmsosRegionFatLabelledCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ Real.exp (ε * ((2 * P.1.card : ℕ) : ℝ)) * 1 :=
      mul_le_mul hcoef hweight (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _

/-- At zero source the actual labelled regional interaction coefficient is the sum of its thin
and fat labels. Finiteness hypotheses ensure the `ENNReal.toReal` conversion is faithful; the
large-β source envelopes discharge them (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionPatternCoefficient_labelled_split
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph)
    (hP : (hmsosRegionPhysicalPattern E P : Set _) ⊆ φ.tiling)
    (hconn : (honeycomb.induce
      (triangleSupport (hmsosRegionPhysicalPattern E P) : Set HexVertex)).Connected)
    (hthin : mixedThinCoefficient φ β hR (hmsosRegionPhysicalPattern E P) ≠ ⊤)
    (hfat : mixedFatCoefficient φ β hR (hmsosRegionPhysicalPattern E P) ≠ ⊤) :
    hmsosRegionPatternCoefficient E φ β hR (fun _ => True) P *
        ∏ e ∈ P.1,
          (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ) =
      hmsosRegionThinLabelledCoefficient E φ β hR w P +
        hmsosRegionFatLabelledCoefficient E φ β hR w P := by
  classical
  let Q := hmsosRegionPhysicalPattern E P
  have hallowed : footprintAvailable φ (fun _ => True) = Set.univ := by
    ext D
    simp [footprintAvailable]
  have hlocal := hmsosIntrinsicRestrictedMixedCoefficient_eq φ β hR
    (fun _ => True) Q hP hconn
  have hsplit := planarMixedSummandSplit φ β hR Q
  have hcoeff : hmsosRegionPatternCoefficient E φ β hR (fun _ => True) P =
      Complex.ofReal (mixedCoefficient φ β hR Q).toReal := by
    rw [hmsosRegionPatternCoefficient_eq_intrinsic]
    rw [hlocal, hallowed, restrictedMixedCoefficient_univ]
  rw [hcoeff, hsplit, ENNReal.toReal_add hthin hfat, Complex.ofReal_add]
  simp only [hmsosRegionThinLabelledCoefficient, hmsosRegionFatLabelledCoefficient,
    Q]
  ring

/-- A nonzero intrinsic HMSOS coefficient is connected and is contained in at least one
reference tiling. Locality then identifies it with the coefficient in every reference that
contains it (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; eq. (4.6) [`eq:direct-fermion-identity`]). -/
theorem hmsosRegionPatternCoefficient_physicalPattern
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern E.graph)
    (hc : hmsosRegionPatternCoefficient E φ β hR r P ≠ 0) :
    (∃ ψ : PlanarFootprintReference,
      (hmsosRegionPhysicalPattern E P : Set (HexVertex × HexVertex)) ⊆ ψ.tiling) ∧
      (honeycomb.induce (triangleSupport (hmsosRegionPhysicalPattern E P))).Connected := by
  classical
  let Q := hmsosRegionPhysicalPattern E P
  rw [hmsosRegionPatternCoefficient_eq_intrinsic E φ β hR r P] at hc
  have hreal : (hmsosIntrinsicRestrictedMixedCoefficient β hR r Q).toReal ≠ 0 := by
    intro hz
    apply hc
    simp [Q, hz]
  have hq : hmsosIntrinsicRestrictedMixedCoefficient β hR r Q ≠ 0 :=
    (ENNReal.toReal_ne_zero.mp hreal).1
  have hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected := by
    by_contra hn
    apply hq
    simp [hmsosIntrinsicRestrictedMixedCoefficient, hn]
  have hcomplete : ∃ ψ : PlanarFootprintReference, (Q : Set _) ⊆ ψ.tiling := by
    by_contra hn
    apply hq
    simp [hmsosIntrinsicRestrictedMixedCoefficient, hconn, hn]
  exact ⟨by simpa [Q] using hcomplete, by simpa [Q] using hconn⟩

/-- The restricted mixed coefficient is finite whenever the two source envelope estimates are
available. The finite-window restriction only lowers the unrestricted nonnegative coefficient;
outside the reference tiling the source coefficient is zero (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRestrictedMixedCoefficient_ne_top_of_envelopes
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop) (P : Finset (HexVertex × HexVertex))
    (c C : ℝ)
    (hthin : mixedThinCoefficient φ β hR P ≤
      ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)))
    (hfat : mixedFatCoefficient φ β hR P ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card))) :
    restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P ≠ ⊤ := by
  classical
  by_cases hP : (P : Set _) ⊆ φ.tiling
  · have hsum : mixedCoefficient φ β hR P =
        mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P :=
      planarMixedSummandSplit φ β hR P
    have hthinTop : mixedThinCoefficient φ β hR P ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hthin
    have hfatTop : mixedFatCoefficient φ β hR P ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfat
    have hsumTop : mixedCoefficient φ β hR P ≠ ⊤ := by
      rw [hsum]
      exact ENNReal.add_ne_top.mpr ⟨hthinTop, hfatTop⟩
    have hle : restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P ≤
        mixedCoefficient φ β hR P := by
      calc
        _ ≤ restrictedMixedCoefficient φ β hR Set.univ P :=
          restrictedMixedCoefficient_mono φ β hR (Set.subset_univ _) P
        _ = _ := restrictedMixedCoefficient_univ φ β hR P
    exact ne_top_of_le_ne_top hsumTop hle
  · have hz := restrictedMixedCoefficient_eq_zero_of_not_pattern φ β hR
      (footprintAvailable φ r) P (not_and_or.mpr (Or.inl hP))
    rw [hz]
    simp

/-- The actual regional coefficient adapter represents the source ENNReal coefficient faithfully
whenever the latter is finite. In particular, finite source envelope bounds establish that the
conversion has not sent `⊤` to zero (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionPatternCoefficient_reconstructs
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern E.graph)
    (hfinite : hmsosIntrinsicRestrictedMixedCoefficient β hR r
      (hmsosRegionPhysicalPattern E P) ≠ ⊤) :
    ENNReal.ofReal (hmsosRegionPatternCoefficient E φ β hR r P).re =
      hmsosIntrinsicRestrictedMixedCoefficient β hR r
        (hmsosRegionPhysicalPattern E P) := by
  rw [hmsosRegionPatternCoefficient_eq_intrinsic]
  rw [Complex.ofReal_re]
  exact ENNReal.ofReal_toReal hfinite

/-- Whenever the source thin and fat envelope estimates apply, the actual available-support
coefficient is finite before it is converted to a real Grassmann coefficient (Corollary 4.9 [`prop:hmsos-fermions`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionPatternCoefficient_finite_of_envelopes
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (P : BipartitePattern E.graph) (c C : ℝ)
    (hthin : ∀ ψ : PlanarFootprintReference,
      (hmsosRegionPhysicalPattern E P : Set _) ⊆ ψ.tiling →
      mixedThinCoefficient ψ β hR (hmsosRegionPhysicalPattern E P) ≤
        ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) *
          (hmsosRegionPhysicalPattern E P).card)))
    (hfat : ∀ ψ : PlanarFootprintReference,
      (hmsosRegionPhysicalPattern E P : Set _) ⊆ ψ.tiling →
      mixedFatCoefficient ψ β hR (hmsosRegionPhysicalPattern E P) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
          (hmsosRegionPhysicalPattern E P).card))) :
    hmsosIntrinsicRestrictedMixedCoefficient β hR r
      (hmsosRegionPhysicalPattern E P) ≠ ⊤ := by
  classical
  let Q := hmsosRegionPhysicalPattern E P
  by_cases hconn : (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected
  · by_cases hcomplete : ∃ ψ : PlanarFootprintReference, (Q : Set _) ⊆ ψ.tiling
    · let ψ := Classical.choose hcomplete
      have hψ : (Q : Set _) ⊆ ψ.tiling := Classical.choose_spec hcomplete
      have hboundThin := hthin ψ (by simpa [Q] using hψ)
      have hboundFat := hfat ψ (by simpa [Q] using hψ)
      unfold hmsosIntrinsicRestrictedMixedCoefficient
      rw [dif_pos hconn, dif_pos hcomplete]
      dsimp
      exact hmsosRestrictedMixedCoefficient_ne_top_of_envelopes ψ β hR r Q c C
        hboundThin hboundFat
    · simp [hmsosIntrinsicRestrictedMixedCoefficient, Q, hconn, hcomplete]
  · simp [hmsosIntrinsicRestrictedMixedCoefficient, Q, hconn]

/-- Restrict a complete plane matching to a finite region whose boundary is closed under
the matching. This derives the nonempty finite matching set needed for normalization from the
source's fixed boundary lift (Corollary 4.9 [`prop:hmsos-fermions`]). -/
noncomputable def hmsosPlaneRegionMatching {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R) : BipartitePerfectMatching E.graph := by
  classical
  let f : Fin n → Fin n := fun b =>
    E.white.symm ⟨whiteVertex (planeMatchingEquiv T (E.black b).1.1), by
      have hm := hclosed (E.black b).1 (E.black b).2.1
      have hb : (E.black b).1 = blackVertex (E.black b).1.1 :=
        Prod.ext rfl (E.black b).2.2
      rw [hb, planeMatching_mate_black] at hm
      exact ⟨hm, rfl⟩⟩
  have hf : Function.Injective f := by
    intro b₁ b₂ h
    have hh : whiteVertex (planeMatchingEquiv T (E.black b₁).1.1) =
        whiteVertex (planeMatchingEquiv T (E.black b₂).1.1) := by
      have hh := congrArg (fun i => (E.white i).1) h
      simpa [f] using hh
    have hmate := congrArg T.mate hh
    rw [← planeMatching_mate_black T (E.black b₁).1.1,
      ← planeMatching_mate_black T (E.black b₂).1.1,
      T.involutive, T.involutive] at hmate
    have hcoord := congrArg Prod.fst hmate
    have hvertex : (E.black b₁).1 = (E.black b₂).1 := by
      apply Prod.ext
      · exact hcoord
      · exact ((E.black b₁).2.2).trans ((E.black b₂).2.2).symm
    exact E.black.injective (Subtype.ext hvertex)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (by
    constructor
    · exact hf
    · exact Finite.injective_iff_surjective.mp hf)
  refine ⟨e, ?_⟩
  intro b
  rw [E.mem_graph_edges]
  have hb : (E.black b).1 = blackVertex (E.black b).1.1 :=
    Prod.ext rfl (E.black b).2.2
  have hm := T.adjacent (E.black b).1
  rw [hb, planeMatching_mate_black] at hm
  have hw : (E.white (f b)).1 = whiteVertex (planeMatchingEquiv T (E.black b).1.1) := by
    simp [f]
  rw [hb]
  simpa [e, f] using hm

/-- The finite source clauses apply to the actual mixed coefficient, with no arbitrary
coefficient family left in the conclusion. -/
theorem hmsosRegionPatternAlgebraSource
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (K A : Fin n × Fin n → ℂ) :
    HmsosPatternAlgebraSourceProperty E.graph
      (hmsosRegionPatternCoefficient E φ β hR r) K A := by
  rcases patternAlgebra E.graph (hmsosRegionPatternCoefficient E φ β hR r) K A with
    ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount⟩
  refine ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount, ?_⟩
  intro P F ρ hρ hA hzero
  exact hmsosPatternSourceCoefficient_norm_le
    (hmsosRegionPatternCoefficient E φ β hR r) P K A F ρ hA hzero

/-- The same finite source clauses on the auxiliary window, again with the actual mixed
coefficient and zero coefficients on auxiliary patterns. -/
theorem hmsosAuxWindowPatternAlgebraSource {n : ℕ}
    (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop)
    (K A : Fin (n + n) × Fin (n + n) → ℂ) :
    HmsosPatternAlgebraSourceProperty (completeWindowGraph (n + n))
      (hmsosAuxWindowPatternCoefficient G b u φ β hR r) K A := by
  rcases patternAlgebra (completeWindowGraph (n + n))
      (hmsosAuxWindowPatternCoefficient G b u φ β hR r) K A with
    ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount⟩
  refine ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount, ?_⟩
  intro P F ρ hρ hA hzero
  exact hmsosPatternSourceCoefficient_norm_le
    (hmsosAuxWindowPatternCoefficient G b u φ β hR r) P K A F ρ hA hzero

/-- The finite planar identity with the source's actual HMSOS pattern coefficients. The fixed
boundary lift supplies the common Kasteleyn phase through the planar application
(eq. (4.6) [`eq:direct-fermion-identity`]). -/
theorem hmsosFermions_planarIdentity
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop)
    (w : LiquidHoneycombWeights) (A : Fin n × Fin n → ℂ) :
    ∃ hK : (bipartiteSourceKernel E.graph
        (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0).det ≠ 0,
      bipartiteFreeExpectation
        (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) (fun M =>
        bipartitePatternPolynomial (hmsosRegionPatternCoefficient E φ β hR r) M *
          Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel E.graph
        (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0)
        hK (bipartiteSourceInteractionExponential
          (hmsosRegionPatternCoefficient E φ β hR r)
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) A) := by
  have hpos : ∀ e ∈ E.graph.edges,
      0 < planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 := by
    intro e he
    have hadj := (E.mem_graph_edges e.1 e.2).mp he
    have hb : (E.black e.1).1 = blackVertex (E.black e.1).1.1 :=
      Prod.ext rfl (E.black e.1).2.2
    rw [hb] at hadj
    obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
    change 0 < planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1
    rw [congrArg (fun v : HexVertex => v.1) hi]
    change 0 < planeEdgeWeight w (E.black e.1).1.1
      (honeycombNeighborCoord (E.black e.1).1.1 i)
    rw [planeEdgeWeight_neighbor]
    fin_cases i <;> simp [w.a_pos, w.b_pos, w.c_pos]
  exact directFermionIdentity_planar E T hclosed
    (hmsosRegionPatternCoefficient E φ β hR r)
    (fun e => planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1) A hpos
    (hmsosPlaneRegionMatching E T hclosed)

/-- The infinite-volume identity with the actual HMSOS coefficient adapter, conditional only
on the weighted bulk local statistics input for the infinite free-law bridge (eq. (4.6) [`eq:direct-fermion-identity`]). -/
theorem hmsosFermions_infiniteIdentity_of_weightedBulkLocalStatistics
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
    {n : ℕ} (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges,
      honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop) (a : WindowEdge G → ℂ) :
    (∫ M, windowPatternSourceObservable G
      (hmsosAuxWindowPatternCoefficient G b u φ β hR r) a
      (planeWindowRecord G b u M) ∂μ) =
      gaussianExpectation (planePatternFreeKernel w b u)
        (planePatternFreeKernel_det_ne_zero w b u)
        (bipartiteSourceInteractionExponential
          (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
          (fun e => completedWindowKernel (physicalWindowKernel w b u)
            (planeWindowCovariance w b u) e.1 e.2)
          (augmentedWindowSource G a)) := by
  exact directFermionIdentity_infinite_of_weightedBulkLocalStatistics hbulk
    w μ hμ hlim G b u hadj (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
    (hmsosAuxWindowPatternCoefficient_supported G b u φ β hR r) a

/-- The source's actual finite-window defect partition function is the mixed-coefficient gas.
This is the configuration-fiber identity and component grouping of `lem:mixed-locality`, with
the available-support restriction induced by `r` (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosFermions_mixedCoefficientFiberIdentity
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (r : Finset (HexVertex × HexVertex) → Prop) :
    hmsosConfigurationPartition φ β (footprintAvailable φ r) =
      ∑' G : TilingPatternCollection φ,
        ∏ P ∈ G.val.val,
          restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P := by
  exact mixedLocality_configurationGas φ β hR (footprintAvailable φ r)

/-- The actual finite-window fiber partition over a fixed matching: sum over all pairwise
vertex-disjoint families of enlarged patterns, with each pattern coefficient already summing
its compatible defect decompositions. This is the fiber gas `F(h)` in the proof of Corollary 4.9 [`prop:hmsos-fermions`],
written on the finite matching carrier. -/
@[expose] noncomputable def hmsosRegionFiberPartition
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
    (M : BipartitePerfectMatching E.graph) : ℂ := by
  classical
  exact ∑ C ∈ (Finset.univ : Finset (Finset (BipartitePattern E.graph))).filter
      (IsAllowedBipartitePatternFamily M),
    ∏ P ∈ C, hmsosRegionPatternCoefficient E φ β hR r P

/-- The actual finite-window `Z_{β,h}` above the full tiling obtained by gluing a regional
matching to the fixed boundary lift. The restriction is made on each complete enlarged pattern
and therefore retains its reference footprint (Corollary 4.9 [`prop:hmsos-fermions`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionActualWindowPartition
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (M : BipartitePerfectMatching E.graph) : ENNReal :=
  hmsosConfigurationPartition (hmsosRegionPlaneExtensionReference E B hclosed M) β
    (hmsosEnlargementWindowAvailable
      (hmsosRegionPlaneExtensionReference E B hclosed M) β hR Ω)

/-- The matching-specific actual fiber partition is the source gas on its glued full-plane
tiling. This is the pointwise `Z_{β,h}=F(h)` identity at the configuration level; the remaining
finite-graph bridge must identify this gas with the labelled matching polynomial (the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionActualWindowPartition_eq_patternGas
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (M : BipartitePerfectMatching E.graph) :
    hmsosRegionActualWindowPartition E B hclosed β hR Ω M =
      ∑' G : TilingPatternCollection (hmsosRegionPlaneExtensionReference E B hclosed M),
        ∏ P ∈ G.val.val,
          restrictedMixedCoefficient
            (hmsosRegionPlaneExtensionReference E B hclosed M) β hR
            (hmsosEnlargementWindowAvailable
              (hmsosRegionPlaneExtensionReference E B hclosed M) β hR Ω) P := by
  exact mixedLocality_configurationGas
    (hmsosRegionPlaneExtensionReference E B hclosed M) β hR
    (hmsosEnlargementWindowAvailable
      (hmsosRegionPlaneExtensionReference E B hclosed M) β hR Ω)

/-- If a mixed pattern is not contained in the geometric window, no decomposition whose every
enlarged pattern lies in the window can contribute to its restricted coefficient (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosWindowRestrictedMixedCoefficient_eq_zero_of_not_subset
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω P : Finset (HexVertex × HexVertex)) (hP : ¬ P ⊆ Ω) :
    hmsosWindowRestrictedMixedCoefficient φ β hR Ω P = 0 := by
  classical
  unfold hmsosWindowRestrictedMixedCoefficient restrictedMixedCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  by_cases hF : IsPlanarMixedSummand φ β hR P F ∧
      ∀ D ∈ F, D ∈ hmsosEnlargementWindowAvailable φ β hR Ω
  · have hsubset : P ⊆ Ω := by
      intro e he
      have heunion : e ∈ F.biUnion (enlargedPattern φ β hR) := by
        rw [hF.1.2.2.2.2]
        exact he
      obtain ⟨D, hD, heD⟩ := Finset.mem_biUnion.mp heunion
      exact hF.2 D hD heD
    exact False.elim (hP hsubset)
  · simp [hF]

/-- The source window acts on the full enlarged-pattern union exactly by retaining the ordinary
mixed coefficient inside Ω and setting it to zero outside (Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosWindowRestrictedMixedCoefficient_eq_if
    (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (Ω P : Finset (HexVertex × HexVertex)) :
    hmsosWindowRestrictedMixedCoefficient φ β hR Ω P =
      if P ⊆ Ω then mixedCoefficient φ β hR P else 0 := by
  by_cases hP : P ⊆ Ω
  · simp [hP, hmsosWindowRestrictedMixedCoefficient_eq_mixedCoefficient φ β hR Ω P hP]
  · simp [hP, hmsosWindowRestrictedMixedCoefficient_eq_zero_of_not_subset
      φ β hR Ω P hP]

/-- The actual matching-specific partition is the source's window-truncated hard-core gas on
the glued tiling: the coefficient is `cβ(P)` exactly for patterns inside Ω and zero otherwise
(the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosRegionActualWindowPartition_eq_windowedGas
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (B : HmsosFixedBoundaryLift)
    (hclosed : ∀ v ∈ R, B.matching.mate v ∈ R) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (M : BipartitePerfectMatching E.graph) :
    hmsosRegionActualWindowPartition E B hclosed β hR Ω M =
      ∑' G : TilingPatternCollection (hmsosRegionPlaneExtensionReference E B hclosed M),
        ∏ P ∈ G.val.val,
          (if P ⊆ Ω then
            mixedCoefficient (hmsosRegionPlaneExtensionReference E B hclosed M) β hR P
          else 0) := by
  rw [hmsosRegionActualWindowPartition_eq_patternGas]
  apply tsum_congr
  intro G
  apply Finset.prod_congr rfl
  intro P hP
  exact hmsosWindowRestrictedMixedCoefficient_eq_if
    (hmsosRegionPlaneExtensionReference E B hclosed M) β hR Ω P

/-- The coefficient after imposing the finite geometric window. Requiring the full pattern to lie
in `Ω` is equivalent to requiring every constituent enlarged pattern to lie in `Ω`, since the
pattern is their union (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionWindowPatternCoefficient
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern E.graph) : ℂ :=
  if hΩ : hmsosRegionPhysicalPattern E P ⊆ Ω then
    hmsosRegionPatternCoefficient E φ β hR (fun _ => True) P
  else 0

/-- The windowed interaction coefficient is zero exactly when its enlarged pattern is not
contained in the selected finite geometric window. -/
theorem hmsosRegionWindowPatternCoefficient_eq_zero_of_not_mem
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (P : BipartitePattern E.graph)
    (hΩ : ¬ hmsosRegionPhysicalPattern E P ⊆ Ω) :
    hmsosRegionWindowPatternCoefficient E φ β hR Ω P = 0 := by
  simp [hmsosRegionWindowPatternCoefficient, hΩ]

/-- The finite-window pattern polynomial on a matching, with the source's enlargement-based
restriction (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosRegionWindowFiberPartition
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (Ω : Finset (HexVertex × HexVertex))
    (M : BipartitePerfectMatching E.graph) : ℂ :=
  bipartitePatternPolynomial (hmsosRegionWindowPatternCoefficient E φ β hR Ω) M

/-- The source-weighted fiber observable in a finite auxiliary window. Its first factor is the
actual hard-core pattern-family sum on the occupation record; its second factor is the edge-source
weight (Corollary 4.9 [`prop:hmsos-fermions`]). -/
@[expose] noncomputable def hmsosAuxWindowFiberObservable {n : ℕ}
    (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (a : WindowEdge G → ℂ) (R : Finset (WindowEdge G)) : ℂ :=
  windowRecordPatternPolynomial G c R * Complex.exp (windowRecordSource G a R)

/-- The window fiber observable is precisely the pattern/source observable used by the
infinite-volume Berezin bridge. -/
theorem hmsosAuxWindowFiberObservable_eq_patternObservable {n : ℕ}
    (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (a : WindowEdge G → ℂ) (R : Finset (WindowEdge G)) :
    hmsosAuxWindowFiberObservable G c a R = windowPatternSourceObservable G c a R := rfl

/-- The planar mixed envelopes transferred to the labelled fermion field-count convention:
each thin/fat label retains its own coefficient and rooted family, and a pattern of size `s`
has `2s` field occurrences (eq. (4.6) [`eq:direct-fermion-identity`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
def hmsosFermionFieldEnvelopeTransferClaim : Prop :=
    ∃ (c : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
        ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β)
          (hr : 0 < historyRadius β / 2),
        (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
          (P : Set _) ⊆ φ.tiling →
          (mixedThinCoefficient φ β hR P).toReal ≤
              Real.exp ((-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.card : ℕ) : ℝ)) ∧
            (mixedFatCoefficient φ β hR P).toReal ≤
              Real.exp (ε β * ((2 * P.card : ℕ) : ℝ)) ∧
            (mixedFatCoefficient φ β hR P ≠ 0 →
              2 * historyBudget β ≤ 2 * (P.card : ℝ) ∧
              IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩
                ⟨historyRadius β / 2,hr⟩)) ∧
        (∀ (root : HexVertex) (s : ℕ),
          (rootedMixedThinPatterns β hR root s).Finite ∧
          (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ ((2 * s) / 2)) ∧
        (∀ (root : HexVertex) (s : ℕ+),
          (rootedMixedFatPatterns β hR root s).Finite ∧
          ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤
            Real.exp (ε β * ((2 * (s : ℕ) : ℕ) : ℝ))) ∧
      (∀ {R : Finset HexVertex} {n : ℕ}
        (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference)
        (r : Finset (HexVertex × HexVertex) → Prop)
        (P : BipartitePattern E.graph),
        (hmsosPatternBlackFields P).card = (hmsosPatternWhiteFields P).card ∧
          (hmsosRegionPatternCoefficient E φ β hR r P ≠ 0 →
            (∃ ψ : PlanarFootprintReference,
              (hmsosRegionPhysicalPattern E P : Set (HexVertex × HexVertex)) ⊆ ψ.tiling) ∧
              (honeycomb.induce
                (triangleSupport (hmsosRegionPhysicalPattern E P))).Connected))
          ∧ (∀ {R : Finset HexVertex} {n : ℕ}
            (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference)
            (r : Finset (HexVertex × HexVertex) → Prop)
            (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph),
            (hmsosRegionPhysicalPattern E P : Set _) ⊆ φ.tiling →
            ‖hmsosRegionThinLabelledCoefficient E φ β hR w P‖ ≤
                Real.exp ((-c * β ^ (2 / 5 : ℝ) / 2) * ((2 * P.1.card : ℕ) : ℝ)) ∧
              ‖hmsosRegionFatLabelledCoefficient E φ β hR w P‖ ≤
                Real.exp (ε β * ((2 * P.1.card : ℕ) : ℝ))) ∧
        (∀ {R : Finset HexVertex} {n : ℕ}
          (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference)
          (w : LiquidHoneycombWeights) (P : BipartitePattern E.graph),
          (hP : (hmsosRegionPhysicalPattern E P : Set _) ⊆ φ.tiling) →
          (hconn : (honeycomb.induce
            (triangleSupport (hmsosRegionPhysicalPattern E P) : Set HexVertex)).Connected) →
          hmsosRegionPatternCoefficient E φ β hR (fun _ => True) P *
              ∏ e ∈ P.1,
                (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ) =
            hmsosRegionThinLabelledCoefficient E φ β hR w P +
              hmsosRegionFatLabelledCoefficient E φ β hR w P)

theorem hmsosFermionFieldEnvelopeTransfer :
    hmsosFermionFieldEnvelopeTransferClaim := by
  obtain ⟨c,C,C₀,ε₀,hc,hC,hC₀,hε₀lim,hlarge⟩ := mixedEnvelopes_plane
  let ε : ℝ → ℝ := fun β => ε₀ β +
    Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2) +
      C * Real.exp (-β / 64) / 2
  have hpow : Tendsto (fun β : ℝ => c * β ^ (2 / 5 : ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hc).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)
  have hthinLim : Tendsto (fun β : ℝ => Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow)
  have hlin : Tendsto (fun β : ℝ => β / 64) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hfatLim : Tendsto (fun β : ℝ => C * Real.exp (-β / 64) / 2)
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
    simpa only [Function.comp_apply, neg_div, mul_zero, zero_div] using
      h.div_const (2 : ℝ)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    dsimp [ε]
    simpa using hε₀lim.add hthinLim |>.add hfatLim
  refine ⟨c,C₀,ε,hc,hC₀,hεlim,?_⟩
  filter_upwards [hlarge] with β hβ
  obtain ⟨hR,hε₀,hr,hpatterns,hthinCount,hfatCount⟩ := hβ
  have hε : 0 < ε β := by
    dsimp [ε]
    positivity
  refine ⟨hR,hε,hr,?_,?_,?_,?_,?_,?_⟩
  · intro φ P hP
    obtain ⟨_,ht,hf,_⟩ := hpatterns φ P hP
    refine ⟨hmsosThinCoefficient_fieldCount φ β c hR P hP ht, ?_, ?_⟩
    · apply hmsosFatCoefficient_fieldCount φ β C (ε β) hR P hP hf
      dsimp [ε]
      have hpositive := mul_pos hC (Real.exp_pos (-β / 64))
      nlinarith [Real.exp_pos (-(c * β ^ (2 / 5 : ℝ)) / 2), hpositive, hε₀]
    · intro hfat
      obtain ⟨hsize,hgeom⟩ := (hpatterns φ P hP).2.2.2 hfat
      refine ⟨?_, hgeom.mono_error ?_⟩
      · nlinarith
      · dsimp [ε]
        have hpositive := mul_pos hC (Real.exp_pos (-β / 64))
        nlinarith [Real.exp_pos (-(c * β ^ (2 / 5 : ℝ)) / 2), hpositive]
  · intro root s
    obtain ⟨hfinite,hcount⟩ := hthinCount root s
    refine ⟨hfinite,?_⟩
    have hs : (2 * s) / 2 = s := by omega
    simpa [hs] using hcount
  · intro root s
    obtain ⟨hfinite,hcount⟩ := hfatCount root s
    refine ⟨hfinite,?_⟩
    apply hcount.trans
    apply Real.exp_le_exp.mpr
    have hεmono : ε₀ β ≤ ε β := by
      dsimp [ε]
      have hpositive := mul_pos hC (Real.exp_pos (-β / 64))
      nlinarith [Real.exp_pos (-(c * β ^ (2 / 5 : ℝ)) / 2), hpositive]
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    have hcountExp : ε₀ β * (s : ℝ) ≤
        ε β * ((2 * (s : ℕ) : ℕ) : ℝ) := by
      rw [show ((2 * (s : ℕ) : ℕ) : ℝ) = 2 * (s : ℝ) by norm_num]
      have hone := mul_le_mul_of_nonneg_right hεmono hs
      have htwo : ε β * (s : ℝ) ≤ ε β * (2 * (s : ℝ)) := by
        nlinarith [mul_nonneg (le_of_lt hε) hs]
      exact hone.trans htwo
    exact hcountExp
  · intro R n E φ r P
    exact ⟨(hmsosPattern_balanced_and_fieldCount P).1,
      fun hcoef => hmsosRegionPatternCoefficient_physicalPattern E φ β hR r P hcoef⟩
  · intro R n E φ r w P hP
    obtain ⟨_,ht,hf,_⟩ := hpatterns φ (hmsosRegionPhysicalPattern E P) hP
    refine ⟨hmsosRegionThinLabelledCoefficient_norm_le E φ β c hR w P hP ht,
      hmsosRegionFatLabelledCoefficient_norm_le E φ β C (ε β) hR w P hP hf ?_⟩
    dsimp [ε]
    have hpositive := mul_pos hC (Real.exp_pos (-β / 64))
    nlinarith [Real.exp_pos (-(c * β ^ (2 / 5 : ℝ)) / 2), hpositive]
  · intro R n E φ w P hP hconn
    let Q := hmsosRegionPhysicalPattern E P
    obtain ⟨_, hthin, hfat, _⟩ := hpatterns φ Q hP
    have hthinTop : mixedThinCoefficient φ β hR Q ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hthin
    have hfatTop : mixedFatCoefficient φ β hR Q ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfat
    exact hmsosRegionPatternCoefficient_labelled_split E φ β hR w P hP hconn
      hthinTop hfatTop

/-- `prop:hmsos-fermions`, assembled for the source coefficient carrier. The planar
identity is unconditional; the infinite branch is conditional exactly on the weighted
bulk local statistics. The remaining conjuncts expose the actual mixed gas, source algebra,
entire source dependence, and the planar coefficient envelopes in their native lozenge carrier
(Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem propHmsosFermions_footprintCarrier :
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
      (hclosed : ∀ v ∈ R, T.mate v ∈ R)
      (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop)
      (w : LiquidHoneycombWeights) (A : Fin n × Fin n → ℂ),
      ∃ hK : (bipartiteSourceKernel E.graph
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0).det ≠ 0,
        bipartiteFreeExpectation
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) (fun M =>
          hmsosRegionFiberPartition E φ β hR r M *
            Complex.exp (bipartiteMatchingSourceSum M A)) =
        gaussianExpectation (bipartiteSourceKernel E.graph
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0)
          hK (bipartiteSourceInteractionExponential
            (hmsosRegionPatternCoefficient E φ β hR r)
            (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) A)) ∧
    (∀ (hbulk : WeightedBulkLocalStatisticsInput)
      (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
      (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
      {n : ℕ} (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
      (hadj : ∀ e ∈ G.edges,
        honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
      (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop) (a : WindowEdge G → ℂ),
      (∫ M, hmsosAuxWindowFiberObservable G
        (hmsosAuxWindowPatternCoefficient G b u φ β hR r) a
        (planeWindowRecord G b u M) ∂μ) =
        gaussianExpectation (planePatternFreeKernel w b u)
          (planePatternFreeKernel_det_ne_zero w b u)
          (bipartiteSourceInteractionExponential
            (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
            (fun e => completedWindowKernel (physicalWindowKernel w b u)
              (planeWindowCovariance w b u) e.1 e.2)
            (augmentedWindowSource G a))) ∧
    (∀ (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop),
      hmsosConfigurationPartition φ β (footprintAvailable φ r) =
        ∑' G : TilingPatternCollection φ,
          ∏ P ∈ G.val.val,
            restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P) ∧
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (K A : Fin n × Fin n → ℂ),
      HmsosPatternAlgebraSourceProperty E.graph
        (hmsosRegionPatternCoefficient E φ β hR r) K A) ∧
    (∀ (w : LiquidHoneycombWeights) {n : ℕ} (G : FiniteBipartiteGraph n)
      (b u : Fin n ↪ HexCoord) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (a : WindowEdge G → ℂ),
      HmsosPatternAlgebraSourceProperty (completeWindowGraph (n + n))
        (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
        (fun e => completedWindowKernel (physicalWindowKernel w b u)
          (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)) ∧
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (P : BipartitePattern E.graph) (K : Fin n × Fin n → ℂ),
      Differentiable ℂ (fun A : Fin n × Fin n → ℂ =>
        hmsosRegionPatternCoefficient E φ β hR r P *
          ∏ e ∈ P.1, bipartiteSourceWeight K A e)) ∧
    (∀ (w : LiquidHoneycombWeights) {n : ℕ} (G : FiniteBipartiteGraph n)
      (b u : Fin n ↪ HexCoord) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (P : BipartitePattern (completeWindowGraph (n + n)))
      (K : Fin (n + n) × Fin (n + n) → ℂ),
      Differentiable ℂ (fun A : Fin (n + n) × Fin (n + n) → ℂ =>
        hmsosAuxWindowPatternCoefficient G b u φ β hR r P *
          ∏ e ∈ P.1, bipartiteSourceWeight K A e)) ∧
    (∀ {n : ℕ} (G : FiniteBipartiteGraph n)
      (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ),
      0 ≤ ρ → bipartiteAbsoluteTaylorFactor P.1 F₀ ρ ≤
        Real.exp (ρ * (min P.1.card F₀.card : ℝ))) ∧
    (∃ (c C : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β)
        (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        (P : Set _) ⊆ φ.tiling →
        mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P ∧
        mixedThinCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
        mixedFatCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
        (mixedFatCoefficient φ β hR P ≠ 0 → historyBudget β ≤ P.card ∧
          IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
      (∀ (root : HexVertex) (s : ℕ),
        (rootedMixedThinPatterns β hR root s).Finite ∧
        (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε β * s)) ∧
    hmsosFermionFieldEnvelopeTransferClaim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R n E T hclosed φ β hR r w A
    simpa only [hmsosRegionFiberPartition, bipartitePatternPolynomial] using
      hmsosFermions_planarIdentity E T hclosed φ β hR r w A
  · intro hbulk w μ hμ hlim n G b u hadj φ β hR r a
    simpa only [hmsosAuxWindowFiberObservable_eq_patternObservable] using
      hmsosFermions_infiniteIdentity_of_weightedBulkLocalStatistics hbulk
        w μ hμ hlim G b u hadj φ β hR r a
  · exact hmsosFermions_mixedCoefficientFiberIdentity
  · intro R n E φ β hR r K A
    exact hmsosRegionPatternAlgebraSource E φ β hR r K A
  · intro w n G b u φ β hR r a
    exact hmsosAuxWindowPatternAlgebraSource G b u φ β hR r
      (fun e => completedWindowKernel (physicalWindowKernel w b u)
        (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)
  · intro R n E φ β hR r P K
    exact hmsosActualPatternSourceWeight_entire
      (hmsosRegionPatternCoefficient E φ β hR r) P K
  · intro w n G b u φ β hR r P K
    exact hmsosActualPatternSourceWeight_entire
      (hmsosAuxWindowPatternCoefficient G b u φ β hR r) P K
  · intro n G P F₀ ρ hρ
    exact hmsosPatternTaylorFactor_le_min P F₀ ρ hρ
  · exact mixedEnvelopes_plane
  · exact hmsosFermionFieldEnvelopeTransfer

/-!
## Statement — footprint-carrier helper (not `prop:hmsos-fermions`)

Lean statement, verbatim:

```lean
theorem propHmsosFermions_footprintCarrier :
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
      (hclosed : ∀ v ∈ R, T.mate v ∈ R)
      (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop)
      (w : LiquidHoneycombWeights) (A : Fin n × Fin n → ℂ),
      ∃ hK : (bipartiteSourceKernel E.graph
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0).det ≠ 0,
        bipartiteFreeExpectation
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) (fun M =>
          hmsosRegionFiberPartition E φ β hR r M *
            Complex.exp (bipartiteMatchingSourceSum M A)) =
        gaussianExpectation (bipartiteSourceKernel E.graph
          (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) 0)
          hK (bipartiteSourceInteractionExponential
            (hmsosRegionPatternCoefficient E φ β hR r)
            (fun e => (planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1 : ℂ)) A)) ∧
    (∀ (hbulk : WeightedBulkLocalStatisticsInput)
      (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
      (hμ : IsProbabilityMeasure μ) (hlim : IsFreeTorusLocalLimit w μ)
      {n : ℕ} (G : FiniteBipartiteGraph n) (b u : Fin n ↪ HexCoord)
      (hadj : ∀ e ∈ G.edges,
        honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
      (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop) (a : WindowEdge G → ℂ),
      (∫ M, hmsosAuxWindowFiberObservable G
        (hmsosAuxWindowPatternCoefficient G b u φ β hR r) a
        (planeWindowRecord G b u M) ∂μ) =
        gaussianExpectation (planePatternFreeKernel w b u)
          (planePatternFreeKernel_det_ne_zero w b u)
          (bipartiteSourceInteractionExponential
            (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
            (fun e => completedWindowKernel (physicalWindowKernel w b u)
              (planeWindowCovariance w b u) e.1 e.2)
            (augmentedWindowSource G a))) ∧
    (∀ (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
      (r : Finset (HexVertex × HexVertex) → Prop),
      hmsosConfigurationPartition φ β (footprintAvailable φ r) =
        ∑' G : TilingPatternCollection φ,
          ∏ P ∈ G.val.val,
            restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P) ∧
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (K A : Fin n × Fin n → ℂ),
      HmsosPatternAlgebraSourceProperty E.graph
        (hmsosRegionPatternCoefficient E φ β hR r) K A) ∧
    (∀ (w : LiquidHoneycombWeights) {n : ℕ} (G : FiniteBipartiteGraph n)
      (b u : Fin n ↪ HexCoord) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (a : WindowEdge G → ℂ),
      HmsosPatternAlgebraSourceProperty (completeWindowGraph (n + n))
        (hmsosAuxWindowPatternCoefficient G b u φ β hR r)
        (fun e => completedWindowKernel (physicalWindowKernel w b u)
          (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)) ∧
    (∀ {R : Finset HexVertex} {n : ℕ}
      (E : HoneycombRegionEnumeration R n) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (P : BipartitePattern E.graph) (K : Fin n × Fin n → ℂ),
      Differentiable ℂ (fun A : Fin n × Fin n → ℂ =>
        hmsosRegionPatternCoefficient E φ β hR r P *
          ∏ e ∈ P.1, bipartiteSourceWeight K A e)) ∧
    (∀ (w : LiquidHoneycombWeights) {n : ℕ} (G : FiniteBipartiteGraph n)
      (b u : Fin n ↪ HexCoord) (φ : PlanarFootprintReference) (β : ℝ)
      (hR : 2 ≤ historyRadius β) (r : Finset (HexVertex × HexVertex) → Prop)
      (P : BipartitePattern (completeWindowGraph (n + n)))
      (K : Fin (n + n) × Fin (n + n) → ℂ),
      Differentiable ℂ (fun A : Fin (n + n) × Fin (n + n) → ℂ =>
        hmsosAuxWindowPatternCoefficient G b u φ β hR r P *
          ∏ e ∈ P.1, bipartiteSourceWeight K A e)) ∧
    (∀ {n : ℕ} (G : FiniteBipartiteGraph n)
      (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ),
      0 ≤ ρ → bipartiteAbsoluteTaylorFactor P.1 F₀ ρ ≤
        Real.exp (ρ * (min P.1.card F₀.card : ℝ))) ∧
    (∃ (c C : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β)
        (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        (P : Set _) ⊆ φ.tiling →
        mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P ∧
        mixedThinCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
        mixedFatCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
        (mixedFatCoefficient φ β hR P ≠ 0 → historyBudget β ≤ P.card ∧
          IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
      (∀ (root : HexVertex) (s : ℕ),
        (rootedMixedThinPatterns β hR root s).Finite ∧
        (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root ↑s).Finite ∧
        ((rootedMixedFatPatterns β hR root ↑s).ncard : ℝ) ≤ Real.exp (ε β * s)) ∧
    hmsosFermionFieldEnvelopeTransferClaim
```

* Input: `hbulk` is exactly `WeightedBulkLocalStatisticsInput` and appears only in the infinite-volume conjunct; the finite planar clause is unconditional.
* Liquid weights: both `w : LiquidHoneycombWeights` bind positivity, strict triangle inequalities, and `max_eq_one` normalization.
* Planar lift: `R`, `E`, `T`, and `hclosed` give the enumerated region and closed exterior matching. `hmsosPlaneRegionMatching` constructs the finite matching witness internally.
* Infinite law and window: `μ`, `hμ`, `hlim`, `G`, `b`, `u`, `hadj`, `φ`, `r`, and `a` appear in the second conjunct; `hbulk` occurs only there. The footprint restriction `r` selects the finite window, and auxiliary coefficients vanish by the support theorem.
* Actual coefficient identification: the adapters apply `ENNReal.toReal` to `restrictedMixedCoefficient`; the third conjunct is its fiber/gas identity for `footprintAvailable φ r`.
* Source algebra: the fourth and fifth conjuncts specialize Berezin, common-phase normalization, Taylor equality, gauge covariance, and fixed-count extraction to the adapter coefficients.
* Source dependence and factor: the sixth and seventh conjuncts prove differentiability for the actual labelled monomials; the eighth gives the `exp(ρ min(|P|,|F₀|))` Taylor majorant. The source algebra properties also include the coefficient-level bound `‖c(P)∏K(e)e^{A(e)}‖ ≤ ‖c(P)∏K(e)‖ exp(ρ |P∩F|)` under the finite-source hypotheses.
* Mixed envelopes: the ninth conjunct is `mixedEnvelopes_plane` in its native lozenge-pattern carrier. The tenth conjunct transfers thin/fat coefficient bounds and rooted counts to the `2 |P|` labelled field-count convention.
* Intrinsic coefficient: `hmsosIntrinsicRestrictedMixedCoefficient` and its locality theorem give one coefficient for every connected pattern that occurs in a reference, independent of which containing reference is used. Thus the finite lift `T` need not be compatible with the parameter `φ`.
* Field-count transfer: the last conjunct includes equality of black and white field counts, connected physical support whenever the actual coefficient is nonzero, thin/fat labelled coefficients including the Kasteleyn edge-weight products, the `|S(P)| = 2 |P|` conversion, fat size/geometric conditions, and rooted counts in the field-count convention. The edge products have modulus at most one by normalized liquid weights.
* The theorem's finite-law integrand is `hmsosRegionFiberPartition`. `hmsosRegionActualWindowPartition` is the actual `Z_{β,h}` for the glued matching, and its connected lozenge gas has been identified with coefficients on the matching's physical patterns. The reindexing between window-restricted tiling families and finite matching families is not used by this node. Finiteness of the window coefficients before `ENNReal.toReal` is not proved here. The theorem still takes a footprint predicate `r` rather than the source window `Ω`; the enlarged-pattern-window adapters are not used by this node. The infinite-volume thin/fat labelled envelope split is proved in `HmsosFermionsInfiniteBounds`, but is not conjoined into this node.

-/

end TiltedIsing.Impl.Dimers

end
