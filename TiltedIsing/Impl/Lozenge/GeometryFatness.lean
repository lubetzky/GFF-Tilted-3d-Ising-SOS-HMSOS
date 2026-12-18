-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryArea
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Fatness of stack witnesses

See the proof of Proposition 3.6 [`prop:stack-witness`]: the geometric ball core supplies the fat part; the
tiling-closure shell and discarded pieces supply the exceptional part.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric MeasureTheory

/-- Transferring an area-ratio inequality through the existing diagonal chart,
§2 [`sec:tetris`]; §3.1.2 [`sec:fattening`]. -/
theorem volume_le_of_diagonalEuclidean_image_le {S T : Set DiagonalPoint} {a : ENNReal}
    (h : volume (diagonalEuclidean '' S) ≤ a * volume (diagonalEuclidean '' T)) :
    volume S ≤ a * volume T := by
  obtain ⟨k, hk, he⟩ := diagonalArea_image_ratio
  rw [he S, he T, mul_left_comm a (k : ENNReal)] at h
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hk.ne') ENNReal.coe_ne_top).mp h

/-- An open geometric core is contained pointwise in its positive-area tiling
closure. This retains boundary points of tiles (the proof of Proposition 3.6 [`prop:stack-witness`]). -/
theorem openCore_subset_coveredRegion (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) {A : Set DiagonalPoint} (hA : IsOpen A) :
    A ⊆ coveredRegion (tilingClosure φ A) := by
  intro x hx
  obtain ⟨v, hv⟩ := exists_mem_triangleRegion x
  obtain ⟨e, ⟨he, hve⟩, _⟩ := hφ.2 v
  have hsub : triangleRegion v ⊆ lozengeRegion e := by
    rcases hve with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hp := diagonalArea_triangleRegion_inter_pos hA hv hx
  have heA : e ∈ tilingClosure φ A := ⟨he, hp.trans_le (by
    unfold diagonalArea
    exact mul_le_mul' le_rfl (measure_mono (inter_subset_inter_left A hsub)))⟩
  exact Set.mem_iUnion₂.mpr ⟨e, heA, hsub hv⟩

/-- Each radius-R open ball is a union of radius-R/2 open balls, including all
its points. This is the final geometric observation in the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem ballUnion_halfRadius (S : Set GeometryPlane) {R : ℝ} (hR : 0 < R) :
    ballUnion S R = ballUnion (ballUnion S (R / 2)) (R / 2) := by
  symm
  change (⋃ c ∈ ballUnion S (R / 2), ball c (R / 2)) = _
  rw [← thickening_eq_biUnion_ball]
  unfold ballUnion
  simp_rw [thickening_iUnion,
    thickening_ball (by linarith : 0 < R / 2) (by linarith : 0 < R / 2),
    show R / 2 + R / 2 = R by ring]

/-- Pulling back a Euclidean ball union uses exactly the triangular metric. -/
theorem preimage_ballUnion (S : Set GeometryPlane) (r : ℝ) :
    diagonalEuclidean ⁻¹' ballUnion S r =
      triangularBallUnion (diagonalEuclidean ⁻¹' S) r := by
  ext x
  simp only [ballUnion, Set.mem_preimage, Set.mem_iUnion, triangularBallUnion,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨d, rfl⟩ := diagonalEuclidean_surjective c
    exact ⟨d, hc, by rwa [← diagonalEuclidean_preimage_ball]⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨diagonalEuclidean c, hc, by rwa [← diagonalEuclidean_preimage_ball] at hx⟩

/-- Fatness from the actual finite tiling closure and tile remainder,
the proof of Proposition 3.6 [`prop:stack-witness`]. This helper keeps its decomposition hypotheses explicit. -/
theorem isFat_of_ballClosure_remainder
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (W E : Finset (HexVertex × HexVertex)) (centers : Set GeometryPlane)
    {R δ : ℝ} (hR : 2 ≤ R) (hδ : 0 ≤ δ)
    (hWφ : (W : Set _) ⊆ φ)
    (hW : (W : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion centers R) ∪ E)
    (hE : (E.card : ℝ) ≤ δ * W.card) :
    IsFat (coveredRegion (W : Set _))
      ⟨48 / R + 32 * δ, by
        have hRp : 0 < R := by linarith
        positivity⟩
      ⟨R / 2, by linarith⟩ := by
  let A := diagonalEuclidean ⁻¹' ballUnion centers R
  let V := coveredRegion (W : Set _)
  have hRpos : 0 < R := by linarith
  have hAopen : IsOpen A := (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).preimage
    diagonalEuclideanEquiv.continuous
  have hAV : A ⊆ V := (openCore_subset_coveredRegion φ hφ hAopen).trans (by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨e, hW ▸ Or.inl he, hxe⟩)
  have hdecomp : V ⊆ coveredRegion (tilingClosure φ A) ∪ coveredRegion (E : Set _) := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    rw [hW] at he
    exact he.elim (fun he => Or.inl (Set.mem_iUnion₂.mpr ⟨e, he, hxe⟩))
      (fun he => Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, hxe⟩))
  have hshell : volume (coveredRegion (tilingClosure φ A) \ A) ≤
      ENNReal.ofReal (48 / R) * volume A := by
    apply volume_le_of_diagonalEuclidean_image_le
    rw [Set.image_diff diagonalEuclidean_injective,
      Set.image_preimage_eq _ diagonalEuclidean_surjective]
    exact (measure_mono (Set.sdiff_subset_sdiff_left
      (euclideanTilingClosure_subset φ hφ (ballUnion centers R)))) |>.trans
      ((ballUnion_outer_shell centers hRpos (by norm_num : (0 : ℝ) ≤ 8)).trans (by
        gcongr
        have hi : 0 ≤ 1 / R := by positivity
        have hi2 : 1 / R ≤ 1 / 2 := (div_le_iff₀ hRpos).mpr (by linarith)
        have he : 2 * 8 / R + (8 / R) ^ 2 = 16 * (1 / R) + 64 * (1 / R) ^ 2 := by ring
        rw [he, show 48 / R = 48 * (1 / R) by ring]
        nlinarith))
  refine ⟨A, V \ A, (union_diff_cancel hAV).symm, ?_, ?_⟩
  · refine ⟨diagonalEuclidean ⁻¹' ballUnion centers (R / 2), ?_⟩
    dsimp only [A]
    rw [ballUnion_halfRadius centers hRpos, preimage_ballUnion]
  · unfold diagonalArea
    have hbound : volume (V \ A) ≤ ENNReal.ofReal (48 / R + 32 * δ) * volume V := by
      calc
        _ ≤ volume ((coveredRegion (tilingClosure φ A) \ A) ∪ coveredRegion (E : Set _)) := by
          apply measure_mono
          intro x hx
          exact (hdecomp hx.1).elim (fun h => Or.inl ⟨h, hx.2⟩) Or.inr
        _ ≤ volume (coveredRegion (tilingClosure φ A) \ A) + volume (coveredRegion (E : Set _)) :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal (48 / R) * volume V + ENNReal.ofReal (32 * δ) * volume V := by
          apply add_le_add
          · exact hshell.trans (mul_le_mul' le_rfl (measure_mono hAV))
          · exact coveredRegion_remainder_area φ hφ W E hWφ hδ hE
        _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    calc
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
          (ENNReal.ofReal (48 / R + 32 * δ) * volume V) := mul_le_mul' le_rfl hbound
      _ = _ := by ring

/-- Increasing the exceptional-area allowance preserves fatness. -/
theorem IsFat.mono_error {W : Set DiagonalPoint} {ε ε' r : {x : ℝ // 0 < x}}
    (h : IsFat W ε r) (he : ε.val ≤ ε'.val) : IsFat W ε' r := by
  obtain ⟨F, E, hW, hF, hE⟩ := h
  exact ⟨F, E, hW, hF, hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl)⟩

/-- A six-class presentation supplies the actual fat core, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem SixUnionPresentation.isFat {R δ κ : ℝ} {s : ℕ}
    (p : SixUnionPresentation R δ κ s) (hR : 2 ≤ R) (hδ : 0 ≤ δ) :
    IsFat (coveredRegion (p.tiles : Set _))
      ⟨48 / R + 32 * δ, by
        have hRp : 0 < R := by linarith
        positivity⟩
      ⟨R / 2, by linarith⟩ := by
  let centers := ⋃ i : Fin 6, p.centers i
  have hA : ballUnion centers R = ⋃ i : Fin 6, ballUnion (p.centers i) R := by
    ext x
    simp only [centers, ballUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨c, ⟨i, hc⟩, hx⟩
      exact ⟨i, c, hc, hx⟩
    · rintro ⟨i, c, hc, hx⟩
      exact ⟨c, ⟨i, hc⟩, hx⟩
  have hcl : tilingClosure p.tiling (diagonalEuclidean ⁻¹' ballUnion centers R) =
      ⋃ i : Fin 6, (p.classes i : Set _) := by
    rw [hA, Set.preimage_iUnion, tilingClosure_iUnion]
    simp_rw [← p.closure_eq]
  apply isFat_of_ballClosure_remainder p.tiling p.perfect p.tiles p.remainder centers
    hR hδ p.subset_tiling
  · rw [hcl, p.union_eq]
    ext e
    simp
  · simpa only [p.size_eq] using p.remainder_le

/-- `prop:stack-witness#fatness`, the proof of Proposition 3.6 [`prop:stack-witness`]. The witness is the
same deterministic enlargement built from every retained long row. -/
theorem stackWitness_fatness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ (W : Finset (HexVertex × HexVertex)) (hε : 0 < C / R + C * L / B)
          (hr : 0 < R / 2),
        (W : Set _) = stackEnlargement φ T pieces L R ∧
        IsFat (coveredRegion (W : Set _)) ⟨C / R + C * L / B, hε⟩ ⟨R / 2, hr⟩ := by
  obtain ⟨Ce, hCe, he⟩ := stackWitness_classExceptionalCount C₀ hC₀
  let C := max 48 (32 * Ce)
  have h48 : 48 ≤ C := le_max_left _ _
  have h32 : 32 * Ce ≤ C := le_max_right _ _
  have hC : 0 < C := by linarith
  have hCeC : Ce ≤ C := by linarith
  refine ⟨C, hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRp)) hL
  have hBp : 0 < B := lt_of_lt_of_le (mul_pos hC hLp) hB
  obtain ⟨p, hpφ, hpW, _⟩ := he R L B m hR
    ((mul_le_mul_of_nonneg_right hCeC (sq_nonneg R)).trans hL)
    ((mul_le_mul_of_nonneg_right hCeC hLp.le).trans hB) hm
    ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  refine ⟨p.tiles, by positivity, by linarith, hpW, ?_⟩
  apply (p.isFat hR (by positivity)).mono_error
  change 48 / R + 32 * (Ce * L / B) ≤ C / R + C * L / B
  have h₁ := div_le_div_of_nonneg_right h48 hRp.le
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h32 hLp.le) hBp.le
  convert add_le_add h₁ h₂ using 1 <;> ring

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness#fatness`

```lean
theorem stackWitness_fatness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R L B m : ℝ,
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ φ →
      (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
      T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
      B * m ≤ T.card →
      ∃ (W : Finset (HexVertex × HexVertex)) (hε : 0 < C / R + C * L / B)
          (hr : 0 < R / 2),
        (W : Set _) = stackEnlargement φ T pieces L R ∧
        IsFat (coveredRegion (W : Set _)) ⟨C / R + C * L / B, hε⟩ ⟨R / 2, hr⟩
```

* Constants: `C₀`, `hC₀`, then `∃ C, 0 < C`, before scales, tilings and covers.
* Source radius and scales: `2 ≤ R`, `C * R ^ 2 ≤ L`, `C * L ≤ B`, `1 ≤ m`.
* Full-plane tiling: `φ` and `IsPerfectHoneycombMatching φ`.
* Finite connected pattern: `T`, inclusion in `φ`, and connected triangle support.
* Cover: `pieces`, union equality, at most `C₀ * m` pieces, multiplicity at most `C₀`.
* Mass: `B * m ≤ T.card`.
* All retained cores and tubes: equality of `W` with the existing `stackEnlargement`.
  The proof obtains its six-class presentation from `stackWitness_classExceptionalCount`.
* Core union and closure excess: `SixUnionPresentation.isFat` combines all six cores;
  `isFat_of_ballClosure_remainder` proves the `48/R` shell area bound and the
  remainder area bound internally, without adding either as a source premise.
* Radius-R balls split into radius-R/2 balls: `ballUnion_halfRadius`.
* Fatness: the final `IsFat` has error exactly `C / R + C * L / B`, radius `R / 2`.
* Positive fatness parameters: `hε` and `hr` are existentially supplied proofs,
  rather than extra premises.

-/
