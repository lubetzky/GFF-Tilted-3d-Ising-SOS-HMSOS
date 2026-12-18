-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedImages
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-! # Embedded neighbour charts of the regular canonical patches

The comparison of `lem:finite-size-source-kernels` at the first integration
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) works on the regular class, where every input pattern has
size below the common threshold `a · n` with `a ≤ (18 C)⁻¹`. There, by the proof of Lemma 5.36 [`lem:finite-size-source-kernels`],
lifting and projection are inverse on short trees. This file proves the
chart condition `hpatch` of `torusFirstStep_projectedSelectedFast_images` and of
`torusFirstStep_projectedCanonicalPatch_matrix_gauge` from that size bound:
* `torusFirstStep_period_jetShellSite_lower`: every nonzero period has length at
  least `n / (6 C)` (bounded shape);
* `torusFirstStep_injOn_of_jetShellSite_lt`: a set of diameter below `n / (6 C)`
  embeds in the quotient;
* `torusFirstStep_canonicalPatch_neighbourChart_of_small`: the coordinates of
  the support of a small canonical input, together with their honeycomb
  neighbour coordinates, embed; every patch slot lies in this chart;
* `torusFirstStep_projectedSelectedFast_images_of_small`: the image expansion of
  the selected torus covariance with `hpatch` discharged.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **Nonzero periods are long.** On a torus of an admissible family every
nonzero period has planar length at least `n / (6 C)`. -/
theorem torusFirstStep_period_jetShellSite_lower {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (p : HexCoord) (hp : p ∈ rgPeriodLattice T.basis) (hn : p ≠ 0) :
    (T.scale : ℝ) / (6 * F.shapeConstant) ≤ ‖jetShellSite p‖ := by
  let K := F.shapeConstant
  have hK : 0 < K := F.shapeConstant_pos
  let N := (T.scale : ℝ) / (6 * K)
  have hlo := rgPeriodDistance_lower_of_shape T K hK (F.bounded_shape T hT) p hp hn
  have hup := (periodDistance_comparison true (realHex p) 0).2
  let z := realHex p
  have hnrm : ‖jetShellSite p‖ = momentumNorm z := by
    simp [z, realHex, jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  have hx : |z.1| ≤ momentumNorm z :=
    (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.2])
  have hy : |z.2| ≤ momentumNorm z :=
    (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.1])
  change N ≤ _
  rw [hnrm]
  have hupper : periodDistance true (realHex p) 0 ≤ 2 * momentumNorm z := by
    apply hup.trans
    simpa only [coordinateLength, sub_zero, two_mul] using add_le_add hx hy
  have hdiv : (T.scale : ℝ) / (3 * K) = 2 * N := by dsimp [N]; ring
  rw [hdiv] at hlo
  linarith [hlo.trans hupper]

/-- **Sets of small diameter embed.** If all planar distances in `X` are below
`n / (6 C)`, the quotient map is injective on `X`. -/
theorem torusFirstStep_injOn_of_jetShellSite_lt {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori) (X : Set HexCoord)
    (hX : ∀ x ∈ X, ∀ y ∈ X,
      ‖jetShellSite x - jetShellSite y‖ < (T.scale : ℝ) / (6 * F.shapeConstant)) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) X := by
  intro x hx y hy hxy
  by_contra hne
  have hsub := torusFirstStep_period_jetShellSite_lower F hT (x - y)
    (QuotientAddGroup.eq_iff_sub_mem.mp hxy) (sub_ne_zero.mpr hne)
  have he : jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
    apply Complex.ext <;> simp [jetShellSite, Int.cast_sub]
  rw [he] at hsub
  exact (not_le_of_gt (hX x hx y hy)) hsub

private theorem regularCharts_step_norm_le_one {x y : HexVertex} (h : honeycomb.Adj x y) :
    ‖jetShellSite x.1 - jetShellSite y.1‖ ≤ 1 := by
  have forward {a b : HexVertex} (hf : honeycombForward a b) :
      ‖jetShellSite a.1 - jetShellSite b.1‖ ≤ 1 := by
    obtain ⟨_, _, i, hi⟩ := hf
    rw [hi]
    fin_cases i <;>
      norm_num [jetShellSite, Complex.norm_def, Complex.normSq_apply, honeycombNeighborCoord]
  rcases h with h | h
  · exact forward h
  · rw [norm_sub_rev]
    exact forward h

private theorem regularCharts_walk_norm_le_length {S : Set HexVertex} {x y : S}
    (p : (honeycomb.induce S).Walk x y) :
    ‖jetShellSite x.val.1 - jetShellSite y.val.1‖ ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    simpa only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using
      (norm_sub_le_norm_sub_add_norm_sub (jetShellSite a.val.1) (jetShellSite b.val.1)
        (jetShellSite c.val.1)).trans (add_le_add (regularCharts_step_norm_le_one e) ih)

/-- Two support vertices of a planar pattern are at planar distance at most
`2 |P| - 1`: the support is connected and has `2 |P|` vertices. -/
theorem torusFirstStep_planarPatternSupport_dist_le (P : RGPlanarPattern) {a b : HexVertex}
    (ha : a ∈ rgPlanarPatternSupportFinset P) (hb : b ∈ rgPlanarPatternSupportFinset P) :
    ‖jetShellSite a.1 - jetShellSite b.1‖ + 1 ≤ 2 * (rgPlanarPatternSize P : ℝ) := by
  classical
  let S := rgPlanarPatternSupportFinset P
  have hG : (honeycomb.induce (S : Set HexVertex)).Connected := by
    change (honeycomb.induce (rgPlanarPatternSupportFinset P : Set HexVertex)).Connected
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  obtain ⟨p⟩ := hG.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hp : p.bypass.length < S.card := by
    have hc : Fintype.card ↥(S : Set HexVertex) = S.card :=
      (Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe S)
    exact hc ▸ p.bypass_isPath.length_lt
  have hsize : S.card = 2 * rgPlanarPatternSize P := rgPlanarPatternSupportFinset_card P
  have hlen : (p.bypass.length : ℝ) + 1 ≤ 2 * (rgPlanarPatternSize P : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (hsize ▸ hp))
  have hab := regularCharts_walk_norm_le_length p.bypass
  linarith

/-- The honeycomb neighbour coordinates are at planar distance at most one. -/
theorem torusFirstStep_neighborCoord_dist_le (x : HexCoord) (r : Fin 3) :
    ‖jetShellSite (honeycombNeighborCoord x r) - jetShellSite x‖ ≤ 1 := by
  fin_cases r <;>
    norm_num [jetShellSite, Complex.norm_def, Complex.normSq_apply, honeycombNeighborCoord]

/-- **The neighbour chart of a small planar pattern embeds.** If the pattern
has size below `n / (18 C)`, the coordinates of its support together with their
honeycomb neighbour coordinates embed in the quotient. -/
theorem torusFirstStep_planarPattern_neighbourChart_injOn {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori) (P : RGPlanarPattern)
    (hsmall : (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let V := (rgPlanarPatternSupportFinset P).image Prod.fst
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) := by
  intro V
  have hK : 0 < F.shapeConstant := F.shapeConstant_pos
  let N := (T.scale : ℝ) / (6 * F.shapeConstant)
  have hbound : (rgPlanarPatternSize P : ℝ) < N / 3 := by
    have hdiv : (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) = N / 3 := by
      dsimp [N]; field_simp; ring
    rwa [hdiv] at hsmall
  have hpositive : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
    rw [← rgPlanarPatternEdges_card P]
    obtain ⟨e, he⟩ := P.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
  have near (z : HexCoord) (hz : z ∈ (V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) :
      ∃ a ∈ rgPlanarPatternSupportFinset P, ‖jetShellSite z - jetShellSite a.1‖ ≤ 1 := by
    rcases hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨a, ha, by simp⟩
    · obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a, ha, torusFirstStep_neighborCoord_dist_le a.1 r⟩
  apply torusFirstStep_injOn_of_jetShellSite_lt F hT
  intro x hx y hy
  obtain ⟨a, ha, hax⟩ := near x hx
  obtain ⟨b, hb, hby⟩ := near y hy
  have hab := torusFirstStep_planarPatternSupport_dist_le P ha hb
  have htri : ‖jetShellSite x - jetShellSite y‖ ≤ ‖jetShellSite x - jetShellSite a.1‖ +
      (‖jetShellSite a.1 - jetShellSite b.1‖ + ‖jetShellSite b.1 - jetShellSite y‖) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (jetShellSite a.1) _).trans
      (add_le_add (le_refl _) (norm_sub_le_norm_sub_add_norm_sub _ _ _))
  rw [norm_sub_rev (jetShellSite b.1) (jetShellSite y)] at htri
  change _ < N
  linarith

/-- **`hpatch` from regularity.** For a canonical input whose pattern has size
below `n / (18 C)`, every patch has an embedded neighbour chart containing the
black and white sites of all its slots (one chart serves every patch). -/
theorem torusFirstStep_canonicalPatch_neighbourChart_of_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (k : Fin (firstTreeCanonicalInputData L M p).2.1) :
    ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (firstTreeCanonicalInputData L M p).2.2.patch i = some k →
        (firstTreeCanonicalInputData L M p).2.2.black i ∈ V ∧
          (firstTreeCanonicalInputData L M p).2.2.white i ∈ V := by
  let S := (firstTreeCanonicalInputData L M p).2.2
  refine ⟨(rgPlanarPatternSupportFinset p.1).image Prod.fst,
    torusFirstStep_planarPattern_neighbourChart_injOn F hT p.1 hsmall, ?_⟩
  intro i _
  have hb : blackVertex (S.black i) ∈ rgPlanarPatternSupportFinset p.1 := by
    have he : firstTreePatchVertexEquiv (blackVertex (S.black i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    exact (firstTreePatchVertexEquiv.injective heq) ▸ hv
  have hw : whiteVertex (S.white i) ∈ rgPlanarPatternSupportFinset p.1 := by
    have he : firstTreePatchVertexEquiv (whiteVertex (S.white i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    exact (firstTreePatchVertexEquiv.injective heq) ▸ hv
  exact ⟨Finset.mem_image.mpr ⟨_, hb, rfl⟩, Finset.mem_image.mpr ⟨_, hw, rfl⟩⟩

/-- **Images of the selected torus covariance on the regular class.** The
statement of `torusFirstStep_projectedSelectedFast_images`, with the chart
hypothesis `hpatch` discharged by the size bound `|P_v| < n / (18 C)` of the
regular class (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_projectedSelectedFast_images_of_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let i := firstTreePatchEnum n a
    let j := firstTreePatchEnum n b
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let S'' v := (S v).translate (z v).val
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let image (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y ((S'' j.1).black l)
        ((S'' i.1).white i.2) γ
    Summable (fun γ => ‖image γ‖) ∧
    HasSum image (torusFirstTreesSelectedCovariance K
        (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y) a b) ∧
    image 0 = ((τ (R ((S'' i.1).white i.2)))⁻¹ * τ (R (z j.1).val) *
        torusFirstStepProjectedColumnPhase y (S j.1) j.2) *
      firstTreePatchCovariance S'' D.cutoff a b :=
  torusFirstStep_projectedSelectedFast_images T L M D y hy0 hy1 hy2 p hi
    (fun v k => torusFirstStep_canonicalPatch_neighbourChart_of_small F hT L M (p v) (hsmall v) k)
    z a b

/-- **The projected patch matrix on the regular class.** The gauge identity
`torusFirstStep_projectedCanonicalPatch_matrix_gauge` with its chart hypothesis
discharged by the size bound of the regular class. -/
theorem torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    let n := (firstTreeCanonicalInputData L M p).1
    let S := (firstTreeCanonicalInputData L M p).2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let gB (i : Fin n) := if S.patch i = none then 1 else
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹
    let gW (j : Fin n) := if S.patch j = none then 1 else
      rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))
    K = Matrix.diagonal gB * selectedPatchMatrix S w * Matrix.diagonal gW :=
  torusFirstStep_projectedCanonicalPatch_matrix_gauge T L M p hi w y hy₀ hy₁ hy₂
    (torusFirstStep_canonicalPatch_neighbourChart_of_small F hT L M p hsmall)

end TiltedIsing.Impl.RG
