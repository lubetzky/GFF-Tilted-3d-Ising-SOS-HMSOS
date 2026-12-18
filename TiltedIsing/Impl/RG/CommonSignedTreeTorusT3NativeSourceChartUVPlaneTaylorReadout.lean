-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusSourceRootReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Only the positive field degrees read by the grid need joint absolute mass. -/
theorem GridModes.source_coord_hasSum_of_positiveMass {J : Type*} {n : ℕ}
    (G : GridModes n) (j : ℕ) (K : J → Raw)
    (hK : ∀ d a, 2 ≤ d → Summable (fun z : J × (Fin d → Pt) => ‖K z.1 d a z.2‖))
    (I : Finset (Fin (2*n))) :
    HasSum (fun i => (monomialBasis n).coord I (G.source j (K i)))
      ((monomialBasis n).coord I (G.source j (fun d a x => ∑' i, K i d a x))) := by
  let Z (U : Raw) : Raw := fun d a x => if 2 ≤ d then U d a x else 0
  have hZ (U : Raw) : G.source j (Z U) = G.source j U := by
    unfold GridModes.source
    simp only [Z, Nat.le_add_left 2, ite_true]
  have h := G.source_coord_hasSum_of_summable j (Z ∘ K) (fun d a => by
    by_cases hd : 2 ≤ d
    · simpa only [Function.comp_apply, Z, ite_eq_left hd] using hK d a hd
    · simp only [Function.comp_apply, Z, ite_eq_right hd, norm_zero, summable_zero]) I
  have hSum : (fun d a x => ∑' i, (Z ∘ K) i d a x) = Z (fun d a x => ∑' i, K i d a x) := by
    funext d a x
    by_cases hd : 2 ≤ d <;> simp [Z, hd]
  change HasSum (fun i => (monomialBasis n).coord I (G.source j (Z (K i))))
    ((monomialBasis n).coord I (G.source j (fun d a x => ∑' i, (Z ∘ K) i d a x))) at h
  rw [hSum] at h
  simpa only [hZ] using h

private theorem gridSource_mul_const {n : ℕ} (G : GridModes n) (j : ℕ)
    (U : Raw) (c : ℂ) : G.source j (fun d a x => U d a x * c) = c • G.source j U := by
  unfold GridModes.source
  rw [← map_smul]
  apply congrArg (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.slow j)))
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul]
  congr 1
  have hMul {I J : Type} [Fintype I] (f g : I → J → ℂ) (w : I → ℂ) :
      (∑ i, (∑' x, f i x * c * g i x) * w i) =
        (∑ i, (∑' x, f i x * g i x) * w i) * c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_right_comm (f i _) c]
    rw [tsum_mul_right]
    ring
  let q (b : Fin 4 × AddChar (Pt ⧸ G.period) ℂ) :=
    finiteVolumeBBFGridMomentum G.period G.twist (infraredLabelFlavor b.1,b.2)
  have h := hMul
    (fun (m : Fin (k+2) → JetMultiIndex) (x : Fin (k+2) → Pt) =>
      U (k+2) (fun i => ((a i).1,m i)) x)
    (fun _ x => jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) x)
    (fun m => jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a))
  exact (congrArg (((k+2).factorial : ℂ)⁻¹ * ·) h).trans (by ring)

/-- Under joint mass over labelled source words and field positions,
the finite-grid coefficient reads the Taylor series at the original
planar source positions. Repeated labels occur in the same word index. -/
theorem GridModes.source_coord_hasSum_sourceTaylor_of_jointMass {n : ℕ}
    (G : GridModes n) (j : ℕ) {E : Finset CoefficientRgEdge}
    (U : SourceWord → Raw) (X : CoefficientRgFiniteSource E)
    (C : Algebra n →ₗ[ℂ] ℂ) :
    let J := Σ m : ℕ, Fin (m+1) → E
    let V (i : J) : Raw := fun d a x => U (List.ofFn (Subtype.val ∘ i.2)) d a x *
      ∏ k, X (i.2 k)
    (∀ d a, 2 ≤ d → Summable (fun z : J × (Fin d → Pt) => ‖V z.1 d a z.2‖)) →
    HasSum (fun i : J => (∏ k, X (i.2 k)) *
      C (G.source j (U (List.ofFn (Subtype.val ∘ i.2)))))
      (C (G.source j (fun d a x =>
        ∑' m : ℕ, coefficientRgSourceTaylorSum (m+1)
          (fun e => U (List.ofFn (Subtype.val ∘ e)) d a x) X))) := by
  intro J V hV
  let K : Raw := fun d a x => ∑' i : J, V i d a x
  let L : Raw := fun d a x => ∑' m : ℕ, coefficientRgSourceTaylorSum (m+1)
    (fun e => U (List.ofFn (Subtype.val ∘ e)) d a x) X
  have hKL (d : ℕ) (a : Fin d → JetLeg) (x : Fin d → Pt) (hd : 2 ≤ d) :
      K d a x = L d a x := by
    have h := (hV d a hd).of_norm.comp_injective
      (i := fun i : J => (i,x)) (fun _ _ h => congrArg Prod.fst h)
    change Summable (fun i : J => V i d a x) at h
    change (∑' i : J, V i d a x) = L d a x
    rw [h.tsum_sigma]
    simp only [L, coefficientRgSourceTaylorSum, V, tsum_fintype]
  have hGrid : G.source j K = G.source j L := by
    unfold GridModes.source
    simp only [hKL _ _ _ (Nat.le_add_left 2 _)]
  change HasSum _ (C (G.source j L))
  rw [← hGrid]
  let b := monomialBasis n
  have hC (Y : Algebra n) : C Y = ∑ a, b.coord a Y * C (b a) := by
    calc
      _ = C (∑ a, b.coord a Y • b a) := congrArg C (b.sum_repr Y).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hSum : HasSum (fun i : J => ∑ a, b.coord a (G.source j (V i)) * C (b a))
      (∑ a, b.coord a (G.source j K) * C (b a)) := by
    apply hasSum_sum
    intro a _
    exact (G.source_coord_hasSum_of_positiveMass j V hV a).mul_right _
  have hWeighted : HasSum (fun i : J => C (G.source j (V i))) (C (G.source j K)) := by
    simpa only [← hC] using hSum
  refine hWeighted.congr_fun ?_
  intro i
  rw [show G.source j (V i) = (∏ k, X (i.2 k)) •
    G.source j (U (List.ofFn (Subtype.val ∘ i.2))) from gridSource_mul_const G j _ _,
    map_smul, smul_eq_mul]

end TiltedIsing.Impl.RG.Packet3
