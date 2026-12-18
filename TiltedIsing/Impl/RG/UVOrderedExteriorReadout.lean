-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorFourierDefect

/-! # Signed comparison of two ordered exterior readouts -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Reference.GMT20Parameters

private theorem coord_wedge_eq_det {d f : ℕ} (u : Finset (Fin (2*d)))
    (hu : u.card = f) (w : Fin f → GeneratorSpace d) :
    (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ f w) =
      (Matrix.of fun i j => w i (u.orderEmbOfFin hu j)).det := by
  subst f
  exact coord_retainedWord_eq_probeDet u w

/-- Compare the signed physical coordinate in the requested word order
with the pinned readout in its increasing output order. The determinant
permutes only physical output columns and picks up the word sign. -/
theorem packet9UV_orderedExteriorCoord_eq_prod_mul_of_rows {n d l f : ℕ}
    (hl : l = 2*d) (u : Finset (Fin l)) (v : Finset (Fin (2*f)))
    (hu : u.card = v.card)
    (σ : Equiv.Perm (Fin v.card))
    (A : GeneratorSpace n →ₗ[ℂ] (Fin l → ℂ))
    (B : GeneratorSpace n →ₗ[ℂ] GeneratorSpace f)
    (c : Fin v.card → ℂ)
    (h : ∀ i j, A (Pi.single i 1) (u.orderEmbOfFin hu (σ j)) =
      c j * B (Pi.single i 1) (v.orderEmbOfFin rfl j))
    (X : Algebra n) :
    (σ.sign : ℂ) * ((Pi.basisFun ℂ (Fin l)).ExteriorAlgebra).coord u (ExteriorAlgebra.map A X) =
      (∏ j, c j) * (monomialBasis f).coord v (ExteriorAlgebra.map B X) := by
  classical
  subst l
  let U := (monomialBasis d).coord u
  let V := (monomialBasis f).coord v
  have H : (σ.sign : ℂ) • U.comp (ExteriorAlgebra.map A).toLinearMap =
      (∏ j, c j) • V.comp (ExteriorAlgebra.map B).toLinearMap := by
    apply (monomialBasis n).ext
    intro w
    change (σ.sign : ℂ) * U (ExteriorAlgebra.map A (monomialBasis n w)) =
      (∏ j, c j) * V (ExteriorAlgebra.map B (monomialBasis n w))
    by_cases hw : w.card = v.card
    · rw [TiltedIsing.Impl.Reference.monomialBasis_eq_ιMulti hw
        (w.orderEmbOfFin hw).strictMono (Finset.orderEmbOfFin_mem w hw),
        ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
      unfold U V
      rw [coord_wedge_eq_det u hu, coord_wedge_eq_det v rfl]
      let F : Fin v.card → GeneratorSpace n := fun i => Pi.single (w.orderEmbOfFin hw i) 1
      let M : Matrix (Fin v.card) (Fin v.card) ℂ :=
        Matrix.of fun i j => A (F i) (u.orderEmbOfFin hu j)
      let N : Matrix (Fin v.card) (Fin v.card) ℂ :=
        Matrix.of fun i j => B (F i) (v.orderEmbOfFin rfl j)
      change (σ.sign : ℂ) * M.det = (∏ j, c j) * N.det
      rw [← Matrix.det_permute', ← Matrix.det_mul_row]
      congr 1
      ext i j
      exact h (w.orderEmbOfFin hw i) j
    · rw [TiltedIsing.Impl.Reference.monomialBasis_eq_ιMulti rfl
        (w.orderEmbOfFin rfl).strictMono (Finset.orderEmbOfFin_mem w rfl),
        ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
      unfold U V
      rw [TiltedIsing.Impl.Reference.coord_ιMulti_eq_zero_of_card_ne _
          (fun he => hw (he.symm.trans hu)),
        TiltedIsing.Impl.Reference.coord_ιMulti_eq_zero_of_card_ne _ (Ne.symm hw),
        mul_zero, mul_zero]
  exact DFunLike.congr_fun H X

/-- The ordered physical word contributes exactly the sign of its
enumeration relative to the increasing exterior basis. -/
theorem packet9UV_physicalWordSign_eq_perm {d f : ℕ}
    (u : Finset (Fin (4*d))) (hu : u.card = f) (σ : Equiv.Perm (Fin f))
    (q : Fin f → Fin (4*d)) (hq : ∀ i, q i = u.orderEmbOfFin hu (σ i)) :
    (basis d).repr ((List.ofFn fun i => gen (q i)).prod) u = (σ.sign : ℂ) := by
  classical
  change (basis d).coord u ((List.ofFn fun i => ExteriorAlgebra.ι ℂ
    (Pi.single (q i) 1 : Gen d)).prod) = _
  rw [← ExteriorAlgebra.ιMulti_apply]
  let W (i : Fin f) : Gen d := Pi.single (u.orderEmbOfFin hu i) 1
  have hW : (fun i => (Pi.single (q i) 1 : Gen d)) = W ∘ σ := by
    funext i
    rw [hq]
    rfl
  have hScalar : σ.sign • basis d u = (σ.sign : ℂ) • basis d u := by
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]
  rw [hW, AlternatingMap.map_perm, ← basis_eq_ιMulti hu
    (u.orderEmbOfFin hu).strictMono (Finset.orderEmbOfFin_mem u hu), hScalar, map_smul]
  simp

/-- At a selected ordered row, the pinned Fourier field map evaluates
one canonical generator and supplies one factor of the torus area. -/
theorem packet9UV_fourierTestMap_row (T : ℝ) (hT : 0 < T) (M : ℕ) {d : ℕ}
    (v : Finset (Fin (2*d))) (α : Fin v.card → Bool × Bool)
    (p : Fin v.card → ReferenceDensityRetainedMode T hT M) (j : Fin v.card)
    (i : Fin (2*Fintype.card (ReferenceDensityTorusFieldMode T hT M))) :
    let e (j : Fin v.card) : GeneratorSpace d := Pi.single (v.orderEmbOfFin rfl j) 1
    referenceUV_fourierTestMap T hT M α p e (Pi.single i 1) (v.orderEmbOfFin rfl j) =
      if i = referenceUV_fieldGeneratorIndex (α j).2
        (referenceDensityTorusFieldModeEquiv T hT M ((α j).1,p j)) then (T : ℂ)^2 else 0 := by
  classical
  intro e
  simp only [referenceUV_fourierTestMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, e, Pi.single_apply,
    (v.orderEmbOfFin rfl).injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp [eq_comm]
  · intro k hk hkj
    simp [Ne.symm hkj]
  · simp

end TiltedIsing.Impl.RG.Weak51
