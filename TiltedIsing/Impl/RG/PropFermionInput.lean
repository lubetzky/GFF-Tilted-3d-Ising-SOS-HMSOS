-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientSplitting
public import TiltedIsing.Impl.RG.RGBerezin
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Field

import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Torus pattern and fermion input

The torus-labelled clauses of Proposition 4.6 [`prop:fermion-input`].
This statement uses the orientation-labelled edge-orbit carrier from `RGBerezin` throughout;
short-period parallel edges therefore remain distinct.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
open Classical
open Filter

/-- The triangle support of a torus partial matching has two vertices per labelled lozenge.
This is the torus form of `|S(P)| = 2|P|` (Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgTorusPatternSupport_card {T : RGTorusShape} (P : RGTorusPattern T) :
    (rgTorusPatternSupport P).card = 2 * rgTorusPatternSize P := by
  classical
  have hdisj : (P.1 : Set (RGTorusEdgeOrbit T)).PairwiseDisjoint
      rgTorusEdgeOrbitSupport := by
    intro e he f hf hef
    exact P.2.2.1 e he f hf hef
  rw [rgTorusPatternSupport, rgTorusEdgeFamilySupport,
    Finset.card_biUnion hdisj]
  have hcard : ∀ e ∈ P.1, (rgTorusEdgeOrbitSupport e).card = 2 := by
    intro e he
    have hb : e.1.1.2 = true := e.1.2
    have hw : (rgTorusEdgeWhiteEndpoint e).2 = false := by
      simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]
    have hne : e.1.1 ≠ rgTorusEdgeWhiteEndpoint e := by
      intro h
      have hcolor := congrArg Prod.snd h
      rw [hb, hw] at hcolor
      cases hcolor
    simp [rgTorusEdgeOrbitSupport, hne]
  calc
    (∑ e ∈ P.1, (rgTorusEdgeOrbitSupport e).card) = ∑ e ∈ P.1, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact hcard e he
    _ = 2 * rgTorusPatternSize P := by
      simp [rgTorusPatternSize, mul_comm]

/-- The thin rate after converting the edge count `|P|` to triangle-support size `|S(P)|`.
Its limit is zero as `β` tends to infinity. -/
noncomputable def rgFermionThinRate {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) : ℝ :=
  Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2)

/-- The labelled coefficient of one torus pattern, including its liquid edge factors. -/
noncomputable def rgTorusLabelledCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : RGTorusPattern T) : ℂ :=
  ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) *
    ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e

/-- The labelled thin coefficient induced by the truncation certificate. -/
noncomputable def rgTorusLabelledThinCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ)
    (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : RGTorusPattern T) : ℂ :=
  ((C.torusThinPart T hT P : ℝ) : ℂ) *
    ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e

/-- The labelled fat coefficient induced by the truncation certificate. -/
noncomputable def rgTorusLabelledFatCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ)
    (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : RGTorusPattern T) : ℂ :=
  ((C.torusFatPart T hT P : ℝ) : ℂ) *
    ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e

/-- The source multiplier carried by a labelled torus pattern, with every source mark on an
edge of that pattern (Proposition 4.6 [`prop:fermion-input`]). -/
noncomputable def rgTorusPatternSourceMultiplier {T : RGTorusShape}
    (P : RGTorusPattern T) (A : RGTorusEdgeOrbit T → ℂ) : ℂ :=
  ∏ e ∈ P.1, Complex.exp (A e)

/-- Source analyticity of the exact labelled pattern factor. It is entire on the finite
complex source space because it is a finite product of ordinary exponentials. -/
theorem rgTorusPatternSourceMultiplier_entire {T : RGTorusShape}
    (P : RGTorusPattern T) :
    Differentiable ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
      rgTorusPatternSourceMultiplier P A) := by
  classical
  unfold rgTorusPatternSourceMultiplier
  fun_prop

/-- Shift every labelled edge source incident to a quotient vertex. -/
noncomputable def rgTorusSourceShift {T : RGTorusShape} (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    RGTorusEdgeOrbit T → ℂ :=
  fun e => A e + if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0

/-- The generator coordinate corresponding to one colored quotient vertex. -/
noncomputable def rgBerezinVertexGeneratorIndex (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    Fin (2 * Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let i := (rgBerezinCoordinateIndex T).symm v.1
  exact if v.2 then i.castLE (by omega) else ⟨n + i.val, by omega⟩

/-- Scale one generator in the exterior-algebra generator space. -/
noncomputable def rgBerezinScaleGeneratorSpace (n : ℕ) (k : Fin (2 * n)) (z : ℂ) :
    (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin (2 * n) → ℂ) :=
  LinearMap.pi fun i =>
    (if i = k then z else 1) • LinearMap.proj i

/-- The exterior-algebra substitution that scales the generator `k` by `z`. -/
noncomputable def rgBerezinScaleGeneratorHom (n : ℕ) (k : Fin (2 * n)) (z : ℂ) :
    Algebra n →ₐ[ℂ] Algebra n :=
  ExteriorAlgebra.map (rgBerezinScaleGeneratorSpace n k z)

/-- The selected generator index remembers both the quotient coordinate and the vertex color. -/
theorem rgBerezinVertexGeneratorIndex_injective {T : RGTorusShape} :
    Function.Injective (rgBerezinVertexGeneratorIndex T) := by
  intro v w h
  have hval := congrArg Fin.val h
  rcases v with ⟨vcoord, vcolor⟩
  rcases w with ⟨wcoord, wcolor⟩
  cases vcolor <;> cases wcolor
  · have hcoord : ((rgBerezinCoordinateIndex T).symm vcoord).val =
        ((rgBerezinCoordinateIndex T).symm wcoord).val := by
      simpa [rgBerezinVertexGeneratorIndex] using hval
    have heq : (rgBerezinCoordinateIndex T).symm vcoord =
        (rgBerezinCoordinateIndex T).symm wcoord := Fin.ext hcoord
    have hq := congrArg (rgBerezinCoordinateIndex T) heq
    exact Prod.ext (by simpa using hq) rfl
  · simp [rgBerezinVertexGeneratorIndex, Fin.val_castLE] at hval
    have hvlt := ((rgBerezinCoordinateIndex T).symm vcoord).isLt
    have hwlt := ((rgBerezinCoordinateIndex T).symm wcoord).isLt
    omega
  · simp [rgBerezinVertexGeneratorIndex, Fin.val_castLE] at hval
    have hvlt := ((rgBerezinCoordinateIndex T).symm vcoord).isLt
    have hwlt := ((rgBerezinCoordinateIndex T).symm wcoord).isLt
    omega
  · have hcoord : ((rgBerezinCoordinateIndex T).symm vcoord).val =
        ((rgBerezinCoordinateIndex T).symm wcoord).val := by
      have : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
          ((rgBerezinCoordinateIndex T).symm vcoord).val =
          Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
          ((rgBerezinCoordinateIndex T).symm wcoord).val := by
        simpa [rgBerezinVertexGeneratorIndex] using hval
      omega
    have heq : (rgBerezinCoordinateIndex T).symm vcoord =
        (rgBerezinCoordinateIndex T).symm wcoord := Fin.ext hcoord
    have hq := congrArg (rgBerezinCoordinateIndex T) heq
    exact Prod.ext (by simpa using hq) rfl

/-- The Berezin integral transforms by the scale of the single top-degree generator. -/
theorem rgBerezin_scaleGenerator_integral (n : ℕ) (k : Fin (2 * n)) (z : ℂ)
    (X : Algebra n) :
    berezin n (rgBerezinScaleGeneratorHom n k z X) = z * berezin n X := by
  classical
  let b := Pi.basisFun ℂ (Fin (2 * n))
  let D := rgBerezinScaleGeneratorSpace n k z
  let Φ := rgBerezinScaleGeneratorHom n k z
  have hdet : Matrix.det (D ∘ b) = z := by
    have hmat : (D ∘ b) = Matrix.diagonal (fun i => if i = k then z else 1) := by
      ext i j
      dsimp [D, b]
      rw [Pi.basisFun_apply]
      rw [rgBerezinScaleGeneratorSpace, LinearMap.pi_apply,
        Matrix.diagonal_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.single_apply]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, eq_comm]
    rw [hmat, Matrix.det_diagonal]
    simp [Finset.prod_ite_eq']
  have hdetB : Matrix.det (⇑b) = 1 := by
    have hbmat : (⇑b) = Matrix.diagonal (fun _ : Fin (2 * n) => (1 : ℂ)) := by
      ext i j
      simp [b, Pi.basisFun_apply, Pi.single_apply, Matrix.diagonal, eq_comm]
    rw [hbmat, Matrix.det_diagonal]
    simp
  have hbasis : ∀ s : Finset (Fin (2 * n)),
      berezin n (Φ (monomialBasis n s)) = z * berezin n (monomialBasis n s) := by
    intro s
    by_cases hs : s = Finset.univ
    · subst s
      change berezin n (ExteriorAlgebra.map D (monomialBasis n Finset.univ)) = _
      rw [monomialBasis_univ, ExteriorAlgebra.map_apply_ιMulti]
      simp only [berezin, LinearMap.smul_apply, smul_eq_mul]
      rw [topCoefficient_ιMulti, topCoefficient_ιMulti]
      rw [hdet]
      rw [hdetB]
      ring
    · have hcard : s.card ≠ 2 * n := by
        intro h
        apply hs
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
        simpa using h.symm.le
      change berezin n (ExteriorAlgebra.map D (monomialBasis n s)) = _
      change berezin n (ExteriorAlgebra.map D (b.ExteriorAlgebra s)) =
        z * berezin n (b.ExteriorAlgebra s)
      let s' : Set.powersetCard (Fin (2 * n)) s.card :=
        Set.powersetCard.ofCard (s := s) rfl
      have hsFam : b.ExteriorAlgebra s =
          ExteriorAlgebra.ιMulti_family ℂ s.card (⇑b) s' :=
        ExteriorAlgebra.basis_apply_ofCard (b := b) (s_card := rfl)
      rw [hsFam]
      dsimp only [ExteriorAlgebra.ιMulti_family]
      rw [ExteriorAlgebra.map_apply_ιMulti]
      rw [berezin_ιMulti_eq_zero _ hcard]
      rw [berezin_ιMulti_eq_zero _ hcard]
      simp
  have hlinear : (berezin n).comp Φ.toLinearMap = z • berezin n := by
    apply (Module.Basis.ExteriorAlgebra b).ext
    exact hbasis
  exact congrArg (fun L : Algebra n →ₗ[ℂ] ℂ => L X) hlinear

/-- Scaling the generator of an endpoint scales exactly the paired edge term incident to it. -/
theorem rgBerezinEdgeTerm_sourceShift_eq_scale {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ)
    (e : RGTorusEdgeOrbit T) :
    rgBerezinEdgeTerm T w y (rgTorusSourceShift A v t) e =
      rgBerezinScaleGeneratorHom
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (rgBerezinVertexGeneratorIndex T v) (Complex.exp t)
        (rgBerezinEdgeTerm T w y A e) := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let i := (rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1
  let j := (rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1
  let k := rgBerezinVertexGeneratorIndex T v
  let ib : Fin (2 * n) := i.castLE (by omega)
  let jw : Fin (2 * n) := ⟨n + j.val, by omega⟩
  have hbw : ib ≠ jw := by
    intro h
    have hv := congrArg Fin.val h
    simp only [ib, jw, Fin.val_castLE] at hv
    omega
  have hBcolor : (rgBerezinBlackEndpoint e).2 = true := by
    change (e.1.1).2 = true
    exact e.1.2
  have hWcolor : (rgBerezinWhiteEndpoint e).2 = false := by
    simp [rgBerezinWhiteEndpoint, rgTorusEdgeWhiteEndpoint,
      quotientNeighbor, e.1.2]
  have hidxB : rgBerezinVertexGeneratorIndex T (rgBerezinBlackEndpoint e) = ib := by
    change (if (rgBerezinBlackEndpoint e).2 then
      ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1).castLE (by omega)
      else ⟨n + ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1).val, by omega⟩) = ib
    rw [hBcolor]
    simp [ib, i]
  have hidxW : rgBerezinVertexGeneratorIndex T (rgBerezinWhiteEndpoint e) = jw := by
    change (if (rgBerezinWhiteEndpoint e).2 then
      ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1).castLE (by omega)
      else ⟨n + ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1).val, by omega⟩) = jw
    rw [hWcolor]
    simp [jw, j]
  have hblack : k = ib ↔ v = rgBerezinBlackEndpoint e := by
    constructor
    · intro h
      apply rgBerezinVertexGeneratorIndex_injective
      calc
        rgBerezinVertexGeneratorIndex T v = k := by rfl
        _ = ib := h
        _ = rgBerezinVertexGeneratorIndex T (rgBerezinBlackEndpoint e) := hidxB.symm
    · intro h
      subst v
      exact hidxB
  have hwhite : k = jw ↔ v = rgBerezinWhiteEndpoint e := by
    constructor
    · intro h
      apply rgBerezinVertexGeneratorIndex_injective
      calc
        rgBerezinVertexGeneratorIndex T v = k := by rfl
        _ = jw := h
        _ = rgBerezinVertexGeneratorIndex T (rgBerezinWhiteEndpoint e) := hidxW.symm
    · intro h
      subst v
      exact hidxW
  have hpair :
      rgBerezinScaleGeneratorHom n k (Complex.exp t) (pair i j) =
        (if v = rgBerezinBlackEndpoint e ∨ v = rgBerezinWhiteEndpoint e
          then Complex.exp t else 1) • pair i j := by
    rw [pair, map_mul]
    have hB : rgBerezinScaleGeneratorHom n k (Complex.exp t) (psiB i) =
        (if k = ib then Complex.exp t else 1) • psiB i := by
      change ExteriorAlgebra.map (rgBerezinScaleGeneratorSpace n k (Complex.exp t))
          (ExteriorAlgebra.ι ℂ (Pi.single (i.castLE (by omega)) 1)) = _
      rw [ExteriorAlgebra.map_apply_ι]
      have hgen : rgBerezinScaleGeneratorSpace n k (Complex.exp t)
          (Pi.single (M := fun _ : Fin (2 * n) => ℂ) ib (1 : ℂ)) =
          (if k = ib then Complex.exp t else 1) •
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) ib (1 : ℂ)) := by
        ext q
        change (if q = k then Complex.exp t else 1) *
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) ib (1 : ℂ)) q =
          (if k = ib then Complex.exp t else 1) *
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) ib (1 : ℂ)) q
        by_cases hq : q = ib <;> simp [Pi.single_apply, hq, eq_comm]
      rw [hgen, map_smul]
      congr 1
    have hW : rgBerezinScaleGeneratorHom n k (Complex.exp t) (psiW j) =
        (if k = jw then Complex.exp t else 1) • psiW j := by
      change ExteriorAlgebra.map (rgBerezinScaleGeneratorSpace n k (Complex.exp t))
          (ExteriorAlgebra.ι ℂ (Pi.single ⟨n + j.val, by omega⟩ 1)) = _
      rw [ExteriorAlgebra.map_apply_ι]
      have hgen : rgBerezinScaleGeneratorSpace n k (Complex.exp t)
          (Pi.single (M := fun _ : Fin (2 * n) => ℂ) jw (1 : ℂ)) =
          (if k = jw then Complex.exp t else 1) •
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) jw (1 : ℂ)) := by
        ext q
        change (if q = k then Complex.exp t else 1) *
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) jw (1 : ℂ)) q =
          (if k = jw then Complex.exp t else 1) *
            (Pi.single (M := fun _ : Fin (2 * n) => ℂ) jw (1 : ℂ)) q
        by_cases hq : q = jw <;> simp [Pi.single_apply, hq, eq_comm]
      rw [hgen, map_smul]
      congr 1
    rw [hB, hW]
    have hk : ¬(k = ib ∧ k = jw) := by
      intro hh
      exact hbw (hh.1.symm.trans hh.2)
    have hendpoint : rgBerezinBlackEndpoint e ≠ rgBerezinWhiteEndpoint e := by
      intro heq
      have hcolor := congrArg Prod.snd heq
      rw [hBcolor, hWcolor] at hcolor
      cases hcolor
    have hscale :
        (if k = ib then Complex.exp t else 1) *
          (if k = jw then Complex.exp t else 1) =
        (if v = rgBerezinBlackEndpoint e ∨
          v = rgBerezinWhiteEndpoint e then Complex.exp t else 1) := by
      by_cases hb : v = rgBerezinBlackEndpoint e <;>
        by_cases hw : v = rgBerezinWhiteEndpoint e
      · exact False.elim (hendpoint (hb.symm.trans hw))
      · simp [hblack, hwhite, hb, hw, hendpoint, hendpoint.symm]
      · simp [hblack, hwhite, hb, hw, hendpoint, hendpoint.symm]
      · simp [hblack, hwhite, hb, hw, hendpoint, hendpoint.symm]
    calc
      ((if k = ib then Complex.exp t else 1) • psiB i) *
          ((if k = jw then Complex.exp t else 1) • psiW j) =
          ((if k = ib then Complex.exp t else 1) *
            (if k = jw then Complex.exp t else 1)) • pair i j := by
        calc
          _ = (if k = ib then Complex.exp t else 1) •
              (psiB i * ((if k = jw then Complex.exp t else 1) • psiW j)) := by
            rw [smul_mul_assoc]
          _ = (if k = ib then Complex.exp t else 1) •
              ((if k = jw then Complex.exp t else 1) • pair i j) := by
            rw [mul_smul_comm, pair]
          _ = _ := by rw [smul_smul]
      _ = (if v = rgBerezinBlackEndpoint e ∨
          v = rgBerezinWhiteEndpoint e then Complex.exp t else 1) • pair i j := by
        rw [hscale]
  change (rgBerezinEdgeCoefficient T w y e *
      Complex.exp (A e + if v = rgBerezinBlackEndpoint e ∨
        v = rgBerezinWhiteEndpoint e then t else 0)) • pair i j =
    rgBerezinScaleGeneratorHom n k (Complex.exp t)
      ((rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)) • pair i j)
  rw [Complex.exp_add]
  rw [map_smul, hpair]
  by_cases hv : v = rgBerezinBlackEndpoint e ∨
      v = rgBerezinWhiteEndpoint e <;> simp [hv, smul_smul, mul_assoc]

/-- A homogeneous element of even exterior degree has only even basis coefficients. -/
theorem grassmannEven_of_mem_exteriorPower_even {n k : ℕ} (x : Algebra n)
    (hx : x ∈ ⋀[ℂ]^k (GeneratorSpace n)) (hk : Even k) : GrassmannEven x := by
  intro s hs
  apply monomialBasis_repr_eq_zero_of_mem_exteriorPower x hx s
  intro hks
  exact hs (hks ▸ hk)

/-- Positive-degree homogeneous elements have zero scalar coefficient. -/
theorem grassmannScalarPart_eq_zero_of_mem_exteriorPower_pos {n k : ℕ} (x : Algebra n)
    (hx : x ∈ ⋀[ℂ]^k (GeneratorSpace n)) (hk : 0 < k) :
    grassmannScalarPart n x = 0 := by
  change (monomialBasis n).repr x ∅ = 0
  apply monomialBasis_repr_eq_zero_of_mem_exteriorPower x hx ∅
  simpa using (Nat.ne_of_gt hk)

/-- The black-white pair occupies exterior degree two. -/
theorem rgBerezinPair_mem_exteriorPower (n : ℕ) (i j : Fin n) :
    pair i j ∈ ⋀[ℂ]^2 (GeneratorSpace n) := by
  have hi : n ≤ 2 * n := by omega
  have hj : n + j.val < 2 * n := by omega
  change psiB i * psiW j ∈ ⋀[ℂ]^2 (GeneratorSpace n)
  exact SetLike.mul_mem_graded
    (show psiB i ∈ ⋀[ℂ]^1 (GeneratorSpace n) from by
      simpa only [ExteriorAlgebra.exteriorPower, pow_one, psiB] using
      (LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ)
        (Pi.single (M := fun _ : Fin (2 * n) => ℂ) (i.castLE hi) (1 : ℂ))))
    (show psiW j ∈ ⋀[ℂ]^1 (GeneratorSpace n) from by
      simpa only [ExteriorAlgebra.exteriorPower, pow_one, psiW] using
      (LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ)
        (Pi.single (M := fun _ : Fin (2 * n) => ℂ)
          (⟨n + j.val, hj⟩ : Fin (2 * n)) (1 : ℂ))))

/-- Every labelled edge term is homogeneous of exterior degree two. -/
theorem rgBerezinEdgeTerm_mem_exteriorPower {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (e : RGTorusEdgeOrbit T) :
    rgBerezinEdgeTerm T w y A e ∈
      ⋀[ℂ]^2 (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) := by
  apply Submodule.smul_mem
  exact rgBerezinPair_mem_exteriorPower _ _ _

/-- A finite ordered product of edge terms has degree twice the number of factors. -/
theorem rgBerezinEdgeTermList_mem_exteriorPower {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (l : List (RGTorusEdgeOrbit T)) :
    (l.map (rgBerezinEdgeTerm T w y A)).prod ∈
      ⋀[ℂ]^(2 * l.length)
        (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) := by
  induction l with
  | nil =>
      simpa using (SetLike.one_mem_graded
        (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))))
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hmul := SetLike.mul_mem_graded (rgBerezinEdgeTerm_mem_exteriorPower w y A e) ih
      have hdegree : 2 + 2 * l.length = 2 * (l.length + 1) := by omega
      exact hdegree ▸ hmul

/-- Finite sums preserve the even Grassmann parity. -/
theorem GrassmannEven.finset_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Algebra n) (hf : ∀ a ∈ s, GrassmannEven (f a)) :
    GrassmannEven (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GrassmannEven]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact GrassmannEven.add (hf a (by simp))
        (ih (by intro b hb; exact hf b (by simp [hb])) )

/-- Finite sums of scalar-free Grassmann terms remain scalar-free. -/
theorem grassmannScalarPart_finset_sum_eq_zero {n : ℕ} {α : Type*}
    (s : Finset α) (f : α → Algebra n)
    (hf : ∀ a ∈ s, grassmannScalarPart n (f a) = 0) :
    grassmannScalarPart n (∑ a ∈ s, f a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact grassmannScalarPart_add_eq_zero (hf a (by simp))
        (ih (by intro b hb; exact hf b (by simp [hb])))

/-- The free edge exponent is even and has no scalar term. -/
theorem rgBerezinFreeSource_even_scalar {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    GrassmannEven (rgBerezinFreeSource T w y A) ∧
      grassmannScalarPart _ (rgBerezinFreeSource T w y A) = 0 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have he : ∀ e ∈ rgBerezinEdges T,
      GrassmannEven (rgBerezinEdgeTerm T w y A e) := by
    intro e he
    exact grassmannEven_of_mem_exteriorPower_even _
      (rgBerezinEdgeTerm_mem_exteriorPower w y A e) (by norm_num)
  have hs : ∀ e ∈ rgBerezinEdges T,
      grassmannScalarPart n (rgBerezinEdgeTerm T w y A e) = 0 := by
    intro e he
    exact grassmannScalarPart_eq_zero_of_mem_exteriorPower_pos _
      (rgBerezinEdgeTerm_mem_exteriorPower w y A e) (by norm_num)
  constructor
  · exact GrassmannEven.finset_sum (rgBerezinEdges T) _ he
  · exact grassmannScalarPart_finset_sum_eq_zero (rgBerezinEdges T) _ hs

/-- Each nonempty interaction-pattern monomial is even and has zero scalar term. -/
theorem rgBerezinPatternTerm_even_scalar {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    GrassmannEven (((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
      (P.1.toList.map (rgBerezinEdgeTerm T w y A)).prod) ∧
    grassmannScalarPart (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
      (((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
        (P.1.toList.map (rgBerezinEdgeTerm T w y A)).prod) = 0 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hmem := rgBerezinEdgeTermList_mem_exteriorPower w y A P.1.toList
  have hdegree : Even (2 * P.1.toList.length) := ⟨P.1.toList.length, by ring⟩
  have hlen : 0 < P.1.toList.length := by simpa using P.2.1
  have hpos : 0 < 2 * P.1.toList.length := by omega
  have hmem' : (((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
      (P.1.toList.map (rgBerezinEdgeTerm T w y A)).prod) ∈
      ⋀[ℂ]^(2 * P.1.toList.length) (GeneratorSpace n) :=
    Submodule.smul_mem _ _ hmem
  constructor
  · exact grassmannEven_of_mem_exteriorPower_even _ hmem' hdegree
  · exact grassmannScalarPart_eq_zero_of_mem_exteriorPower_pos _ hmem' hpos

/-- The complete torus RG exponent is even and scalar-free for every edge-source collection. -/
theorem rgBerezinExponent_even_scalar {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    GrassmannEven (rgBerezinFreeSource T w y A +
      rgBerezinPatternPotential D β ξ T hT w y A) ∧
    grassmannScalarPart (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
      (rgBerezinFreeSource T w y A +
        rgBerezinPatternPotential D β ξ T hT w y A) = 0 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  rcases rgBerezinFreeSource_even_scalar w y A with ⟨heFree, hsFree⟩
  have hePatterns : GrassmannEven (rgBerezinPatternPotential D β ξ T hT w y A) := by
    unfold rgBerezinPatternPotential
    exact GrassmannEven.finset_sum Finset.univ _ (by
      intro P hP
      exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A P).1)
  have hsPatterns : grassmannScalarPart n
      (rgBerezinPatternPotential D β ξ T hT w y A) = 0 := by
    unfold rgBerezinPatternPotential
    exact grassmannScalarPart_finset_sum_eq_zero Finset.univ _ (by
      intro P hP
      exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A P).2)
  exact ⟨GrassmannEven.add heFree hePatterns,
    grassmannScalarPart_add_eq_zero hsFree hsPatterns⟩

/-- The free-source sum is carried to its shifted version by scaling the chosen generator. -/
theorem rgBerezinFreeSource_shift_eq_scale {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgBerezinFreeSource T w y (rgTorusSourceShift A v t) =
      rgBerezinScaleGeneratorHom
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (rgBerezinVertexGeneratorIndex T v) (Complex.exp t)
        (rgBerezinFreeSource T w y A) := by
  classical
  unfold rgBerezinFreeSource
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact rgBerezinEdgeTerm_sourceShift_eq_scale w y A v t e

/-- The pattern potential is carried to its shifted version by the same generator scaling. -/
theorem rgBerezinPatternPotential_shift_eq_scale {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgBerezinPatternPotential D β ξ T hT w y (rgTorusSourceShift A v t) =
      rgBerezinScaleGeneratorHom
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (rgBerezinVertexGeneratorIndex T v) (Complex.exp t)
        (rgBerezinPatternPotential D β ξ T hT w y A) := by
  classical
  unfold rgBerezinPatternPotential
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P hP
  rw [map_smul]
  congr 1
  induction P.1.toList with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [rgBerezinEdgeTerm_sourceShift_eq_scale w y A v t e, ih]

/-- Source shifting scales the whole RG exponent by one generator substitution. -/
theorem rgBerezinExponent_shift_eq_scale {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgBerezinFreeSource T w y (rgTorusSourceShift A v t) +
      rgBerezinPatternPotential D β ξ T hT w y (rgTorusSourceShift A v t) =
    rgBerezinScaleGeneratorHom
      (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
      (rgBerezinVertexGeneratorIndex T v) (Complex.exp t)
      (rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A) := by
  rw [rgBerezinFreeSource_shift_eq_scale, rgBerezinPatternPotential_shift_eq_scale,
    map_add]

/-- Exact vertex-gauge covariance of the labelled torus Berezin generating function
(Proposition 4.6 [`prop:fermion-input`]). Distinct orientations remain separate edge orbits throughout. -/
theorem rgBerezin_sourceShift {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgBerezin D β hβ ξ hξ T hT w y hy (rgTorusSourceShift A v t) =
      Complex.exp t * rgBerezin D β hβ ξ hξ T hT w y hy A := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := rgBerezinVertexGeneratorIndex T v
  let Φ := rgBerezinScaleGeneratorHom n k (Complex.exp t)
  let V := rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A
  have hV := (rgBerezinExponent_even_scalar D β ξ T hT w y A).1
  have hScalar := (rgBerezinExponent_even_scalar D β ξ T hT w y A).2
  have hNil : IsNilpotent V := by
    exact grassmannEven_zeroScalar_isNilpotent V hV hScalar
  have hshift : rgBerezinFreeSource T w y (rgTorusSourceShift A v t) +
      rgBerezinPatternPotential D β ξ T hT w y (rgTorusSourceShift A v t) = Φ V := by
    exact rgBerezinExponent_shift_eq_scale D β ξ T hT w y A v t
  have hexp : IsNilpotent.exp
      (rgBerezinFreeSource T w y (rgTorusSourceShift A v t) +
        rgBerezinPatternPotential D β ξ T hT w y (rgTorusSourceShift A v t)) =
      Φ (IsNilpotent.exp V) := by
    rw [hshift]
    exact (IsNilpotent.map_exp hNil Φ).symm
  change berezin n (IsNilpotent.exp
      (rgBerezinFreeSource T w y (rgTorusSourceShift A v t) +
        rgBerezinPatternPotential D β ξ T hT w y (rgTorusSourceShift A v t))) =
      Complex.exp t * berezin n (IsNilpotent.exp V)
  rw [hexp]
  exact rgBerezin_scaleGenerator_integral n k (Complex.exp t) (IsNilpotent.exp V)

/-- A sequence of exponent terms expands as an ordered sum over all source-indexed words. -/
theorem rgBerezin_sum_pow_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Algebra n) (k : ℕ) :
    (∑ i, f i) ^ k =
      ∑ q : Fin k → ι, (List.ofFn fun j => f (q j)).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      let e : (Fin k → ι) × ι ≃ (Fin (k + 1) → ι) :=
        (Equiv.prodComm (Fin k → ι) ι).trans
          (Fin.snocEquiv (fun _ : Fin (k + 1) => ι))
      calc
        (∑ q : Fin k → ι, (List.ofFn fun j => f (q j)).prod * ∑ i, f i) =
            ∑ q : Fin k → ι, ∑ i, (List.ofFn fun j => f (q j)).prod * f i := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [Finset.mul_sum]
        _ = ∑ p : (Fin k → ι) × ι,
              (List.ofFn fun j => f (p.1 j)).prod * f p.2 := by
              symm
              exact Fintype.sum_prod_type' (fun (q : Fin k → ι) (i : ι) =>
                (List.ofFn fun j => f (q j)).prod * f i)
        _ = ∑ q : Fin (k + 1) → ι, (List.ofFn fun j => f (q j)).prod := by
              exact Fintype.sum_equiv e _ _ (by
                rintro ⟨q, a⟩
                change (List.ofFn fun j => f (q j)).prod * f a =
                  (List.ofFn fun j =>
                    f (@Fin.snoc k (fun _ : Fin (k + 1) => ι) q a j)).prod
                rw [List.ofFn_succ']
                simp [Fin.snoc_castSucc, Fin.snoc_last, List.prod_concat])

/-- The scalar coefficient and fixed Grassmann atom for one term of the RG exponent. -/
abbrev RGTorusExponentAtom (T : RGTorusShape) :=
  RGTorusEdgeOrbit T ⊕ RGTorusPattern T

noncomputable def rgBerezinExponentAtomCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) : RGTorusExponentAtom T → ℂ
  | .inl e => rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)
  | .inr P => ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) *
      ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)

noncomputable def rgBerezinExponentAtomValue {T : RGTorusShape} :
    RGTorusExponentAtom T →
      Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
  | .inl e => pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
      ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)
  | .inr P => (P.1.toList.map fun e =>
      pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
        ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)).prod

/-- A pattern's source-weighted pair product factors into its scalar source product and a
source-free Grassmann monomial. -/
theorem rgBerezinEdgeTermList_factor {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (l : List (RGTorusEdgeOrbit T)) :
    (l.map (rgBerezinEdgeTerm T w y A)).prod =
      (l.map (fun e => rgBerezinEdgeCoefficient T w y e * Complex.exp (A e))).prod •
        (l.map fun e =>
          pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
            ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, rgBerezinEdgeTerm]
      rw [ih]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The exponent is a finite linear combination of fixed Grassmann atoms with entire scalar
coefficients, retaining every orientation-labelled torus edge orbit. -/
theorem rgBerezinExponent_eq_atom_sum {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A =
      ∑ i : RGTorusExponentAtom T,
        rgBerezinExponentAtomCoefficient D β ξ hT w y A i •
          rgBerezinExponentAtomValue (T := T) i := by
  classical
  change (∑ e : RGTorusEdgeOrbit T, rgBerezinEdgeTerm T w y A e) +
      (∑ P : RGTorusPattern T,
        ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
          (P.1.toList.map (rgBerezinEdgeTerm T w y A)).prod) = _
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e he
    simp [rgBerezinEdgeTerm, rgBerezinExponentAtomCoefficient,
      rgBerezinExponentAtomValue, rgBerezinEdgeCoefficient]
  · apply Finset.sum_congr rfl
    intro P hP
    rw [rgBerezinEdgeTermList_factor]
    simp [rgBerezinExponentAtomCoefficient, rgBerezinExponentAtomValue,
      rgBerezinEdgeCoefficient, Finset.prod_map_toList, smul_smul, mul_assoc]

/-- The scalar and Grassmann parts of one ordered word in exponent atoms. -/
theorem rgBerezin_list_prod_smul {n : ℕ} {ι : Type*}
    (l : List ι) (c : ι → ℂ) (x : ι → Algebra n) :
    (l.map fun i => c i • x i).prod = (l.map c).prod • (l.map x).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      calc
        (c a • x a) * ((l.map c).prod • (l.map x).prod) =
            c a • (x a * ((l.map c).prod • (l.map x).prod)) := by rw [smul_mul_assoc]
        _ = c a • ((l.map c).prod • (x a * (l.map x).prod)) := by
            rw [mul_smul_comm]
        _ = (c a * (l.map c).prod) • (x a * (l.map x).prod) := by rw [smul_smul]

theorem rgBerezin_sum_power_integral_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (x : ι → Algebra n) (k : ℕ) :
    berezin n ((∑ i, c i • x i) ^ k) =
      ∑ q : Fin k → ι,
        (∏ j, c (q j)) *
          berezin n ((List.ofFn fun j => x (q j)).prod) := by
  classical
  rw [rgBerezin_sum_pow_expansion]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [List.ofFn_comp' q (fun i => c i • x i)]
  rw [rgBerezin_list_prod_smul, map_smul]
  simp only [List.map_ofFn, Fin.prod_ofFn, Function.comp_apply, smul_eq_mul]
  rfl

/-- Scalar formula obtained by integrating a finite exponential after expanding each power
as a finite sum over ordered words. -/
noncomputable def rgBerezinFiniteWordSum {n : ℕ} {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ι → ℂ) (x : ι → Algebra n) : ℂ :=
  ∑ k ∈ Finset.range N, ((Nat.factorial k : ℂ)⁻¹) *
    ∑ q : Fin k → ι,
      (∏ j, c (q j)) *
        berezin n ((List.ofFn fun j => x (q j)).prod)

theorem rgBerezin_finiteExp_integral_eq_word_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ι → ℂ) (x : ι → Algebra n) :
    berezin n (finiteExp N (∑ i, c i • x i)) = rgBerezinFiniteWordSum N c x := by
  classical
  unfold finiteExp rgBerezinFiniteWordSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul, rgBerezin_sum_power_integral_expansion]
  simp only [smul_eq_mul]

/-- The scalar torus generating function is entire in all labelled edge sources. The proof
rewrites the nilpotent exponential to the fixed finite `grassmannExp` polynomial, whose cutoff
depends only on the finite Grassmann carrier (Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgBerezin_entire_sources {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) :
    AnalyticOnNhd ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
      rgBerezin D β hβ ξ hξ T hT w y hy A) Set.univ := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let atoms := RGTorusExponentAtom T
  let c : (RGTorusEdgeOrbit T → ℂ) → atoms → ℂ := fun A i =>
    rgBerezinExponentAtomCoefficient D β ξ hT w y A i
  let x : atoms → Algebra n := rgBerezinExponentAtomValue (T := T)
  let N := (Finset.univ : Finset (Finset (Fin (2 * n)))).card + 1
  let G : (RGTorusEdgeOrbit T → ℂ) → ℂ := fun A =>
    rgBerezinFiniteWordSum N (c A) x
  have hEq : ∀ A, rgBerezin D β hβ ξ hξ T hT w y hy A = G A := by
    intro A
    have hEven := (rgBerezinExponent_even_scalar D β ξ T hT w y A).1
    have hScalar := (rgBerezinExponent_even_scalar D β ξ T hT w y A).2
    have hV : rgBerezinFreeSource T w y A +
        rgBerezinPatternPotential D β ξ T hT w y A = ∑ i, c A i • x i := by
      exact rgBerezinExponent_eq_atom_sum D β ξ T hT w y A
    change berezin n (IsNilpotent.exp
      (rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A)) = G A
    rw [← grassmannExp_eq_nilpotent_exp _ hEven hScalar, grassmannExp, hV]
    exact (rgBerezin_finiteExp_integral_eq_word_sum N (c A) x)
  have hSeries : AnalyticOnNhd ℂ G Set.univ := by
    unfold G rgBerezinFiniteWordSum
    have hCoord : ∀ e : RGTorusEdgeOrbit T,
        AnalyticOnNhd ℂ (fun A : RGTorusEdgeOrbit T → ℂ => A e) Set.univ := by
      intro e
      let eval : (RGTorusEdgeOrbit T → ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj e
      have hEval := eval.comp_analyticOnNhd (analyticOnNhd_id (s := Set.univ))
      convert hEval using 1
      ext A
      simp [eval]
    have hSourceExp : ∀ e : RGTorusEdgeOrbit T,
        AnalyticOnNhd ℂ
          (fun A : RGTorusEdgeOrbit T → ℂ => Complex.exp (A e)) Set.univ := by
      intro e
      exact (hCoord e).cexp
    have hAtom : ∀ i : RGTorusExponentAtom T,
        AnalyticOnNhd ℂ
          (fun A : RGTorusEdgeOrbit T → ℂ =>
            c A i) Set.univ := by
      intro i
      cases i with
      | inl e => simp only [c, rgBerezinExponentAtomCoefficient]; fun_prop
      | inr P => simp only [c, rgBerezinExponentAtomCoefficient]; fun_prop
    fun_prop
  have hfun : (fun A : RGTorusEdgeOrbit T → ℂ =>
      rgBerezin D β hβ ξ hξ T hT w y hy A) = G := funext hEq
  rw [hfun]
  exact hSeries

/-- Source covariance of the labelled source factor, with the exponent recording the number
of edges of the pattern incident to the selected quotient vertex. -/
theorem rgTorusPatternSourceMultiplier_shift {T : RGTorusShape}
    (P : RGTorusPattern T) (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgTorusPatternSourceMultiplier P (rgTorusSourceShift A v t) =
      Complex.exp t ^ (P.1.filter
        (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card *
        rgTorusPatternSourceMultiplier P A := by
  classical
  change (∏ e ∈ P.1,
      Complex.exp (A e + if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0)) = _
  calc
    (∏ e ∈ P.1,
        Complex.exp (A e + if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0)) =
        (∏ e ∈ P.1, Complex.exp (A e)) *
          (∏ e ∈ P.1,
            Complex.exp (if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0)) := by
      simp_rw [Complex.exp_add]
      rw [Finset.prod_mul_distrib]
    _ = Complex.exp t ^
          (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card *
          (∏ e ∈ P.1, Complex.exp (A e)) := by
      have hfilter :
          (∏ e ∈ P.1,
            Complex.exp (if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0)) =
            ∏ e ∈ P.1.filter
              (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e), Complex.exp t := by
        calc
          (∏ e ∈ P.1,
              Complex.exp (if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then t else 0)) =
              ∏ e ∈ P.1,
                if v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e then Complex.exp t else 1 := by
            apply Finset.prod_congr rfl
            intro e he
            split_ifs <;> simp [Complex.exp_zero]
          _ = ∏ e ∈ P.1.filter
                (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e), Complex.exp t := by
            rw [← Finset.prod_filter]
      rw [hfilter, Finset.prod_const]
      ring

/-- A vertex belongs to the support of a matching pattern exactly when one of its labelled
edge orbits is incident to it. -/
theorem rgTorusPatternIncidentEdges_nonempty_iff {T : RGTorusShape}
    (P : RGTorusPattern T) (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).Nonempty ↔
      v ∈ rgTorusPatternSupport P := by
  classical
  constructor
  · rintro ⟨e, he⟩
    rw [rgTorusPatternSupport, rgTorusEdgeFamilySupport, Finset.mem_biUnion]
    refine ⟨e, (Finset.mem_filter.mp he).1, ?_⟩
    simpa [rgTorusEdgeOrbitSupport] using (Finset.mem_filter.mp he).2
  · intro hv
    rw [rgTorusPatternSupport, rgTorusEdgeFamilySupport, Finset.mem_biUnion] at hv
    rcases hv with ⟨e, heP, hev⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨heP, ?_⟩⟩
    simpa [rgTorusEdgeOrbitSupport] using hev

/-- A vertex can be incident to at most one edge orbit in a torus pattern, including on a short
quotient where distinct orientations have the same endpoint pair. -/
theorem rgTorusPatternIncidentEdges_card_le_one {T : RGTorusShape}
    (P : RGTorusPattern T) (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hne
  have hdisj := P.2.2.1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne
  have heV : v ∈ rgTorusEdgeOrbitSupport e := by
    simpa [rgTorusEdgeOrbitSupport] using (Finset.mem_filter.mp he).2
  have hfV : v ∈ rgTorusEdgeOrbitSupport f := by
    simpa [rgTorusEdgeOrbitSupport] using (Finset.mem_filter.mp hf).2
  exact (Finset.disjoint_left.mp hdisj) heV hfV

/-- For a matching pattern the incident-edge count is the support indicator, so its source
factor has the exact vertex-gauge multiplier. -/
theorem rgTorusPatternSourceMultiplier_shift_support {T : RGTorusShape}
    (P : RGTorusPattern T) (A : RGTorusEdgeOrbit T → ℂ)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    rgTorusPatternSourceMultiplier P (rgTorusSourceShift A v t) =
      (if v ∈ rgTorusPatternSupport P then Complex.exp t else 1) *
        rgTorusPatternSourceMultiplier P A := by
  classical
  have hcard :
      (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card =
        if v ∈ rgTorusPatternSupport P then 1 else 0 := by
    by_cases hv : v ∈ rgTorusPatternSupport P
    · have hpos : 0 <
          (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card :=
        Finset.card_pos.mpr ((rgTorusPatternIncidentEdges_nonempty_iff P v).mpr hv)
      have hle := rgTorusPatternIncidentEdges_card_le_one P v
      have heq :
          (P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e)).card = 1 := by
        omega
      simp [hv, heq]
    · have hempty :
          P.1.filter (fun e => v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e heP heV
        exact hv ((rgTorusPatternIncidentEdges_nonempty_iff P v).mp
          ⟨e, Finset.mem_filter.mpr ⟨heP, heV⟩⟩)
      simp [hv, hempty]
  rw [rgTorusPatternSourceMultiplier_shift, hcard]
  by_cases hv : v ∈ rgTorusPatternSupport P <;> simp [hv]

/-- The normalized edge coefficient is bounded by one for unitary twists. -/
theorem rgBerezinEdgeCoefficient_norm_le_one (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1) (T : RGTorusShape)
    (e : RGTorusEdgeOrbit T) : ‖rgBerezinEdgeCoefficient T w y e‖ ≤ 1 := by
  have ha : w.a ≤ 1 := by rw [← w.max_eq_one]; exact le_max_left _ _
  have hb : w.b ≤ 1 := by
    rw [← w.max_eq_one]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : w.c ≤ 1 := by
    rw [← w.max_eq_one]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hweight : ‖rgBerezinLiquidEdgeWeight w e.2‖ ≤ 1 := by
    unfold rgBerezinLiquidEdgeWeight
    split_ifs <;>
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg,
        le_of_lt w.a_pos, le_of_lt w.b_pos, le_of_lt w.c_pos, ha, hb, hc]
  rw [rgBerezinEdgeCoefficient, norm_mul]
  calc
    ‖rgBerezinLiquidEdgeWeight w e.2‖ * ‖y e.2‖ ≤ 1 * 1 :=
      mul_le_mul hweight (le_of_eq (hy e.2)) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- The coefficientwise size of the free-source variation `J_A`, summed over the actual
orientation-labelled edge orbits (Proposition 4.6 [`prop:fermion-input`]). -/
noncomputable def rgBerezinFreeSourceVariationMass {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) : ℝ :=
  ∑ e ∈ rgBerezinEdges T,
    ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)‖

/-- On a source polydisc of radius `ρ≤1`, the actual torus free-source variation is bounded
linearly in `ρ`, with one term for each orientation-labelled quotient edge. -/
theorem rgBerezinFreeSourceVariationMass_le {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ r, ‖y r‖ = 1) (A : RGTorusEdgeOrbit T → ℂ)
    (ρ : ℝ) (hA : ∀ e, ‖A e‖ ≤ ρ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    rgBerezinFreeSourceVariationMass w y A ≤
      ((rgBerezinEdges (T := T)).card : ℝ) * (2 * ρ) := by
  classical
  unfold rgBerezinFreeSourceVariationMass
  calc
    (∑ e ∈ rgBerezinEdges T,
        ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)‖) ≤
      ∑ e ∈ rgBerezinEdges T, (2 * ρ) := by
        apply Finset.sum_le_sum
        intro e he
        exact rgFreeSourceEdgeBound (rgBerezinEdgeCoefficient T w y e) (A e) ρ
          (rgBerezinEdgeCoefficient_norm_le_one w y hy T e) (hA e) hρ hρ1
    _ = ((rgBerezinEdges (T := T)).card : ℝ) * (2 * ρ) := by simp

/-- The source-dependent part of `rgBerezinFreeSource` is exactly the sum of the labelled
`K_y(e)(exp(A(e))-1) ψ_b ψ_w` terms. -/
theorem rgBerezinFreeSource_sub_zero {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezinFreeSource T w y A - rgBerezinFreeSource T w y (fun _ => 0) =
      ∑ e ∈ rgBerezinEdges T,
        (rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)) •
          pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
            ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1) := by
  classical
  rw [rgBerezinFreeSource, rgBerezinFreeSource, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [rgBerezinEdges, rgBerezinEdgeTerm, rgBerezinEdgeCoefficient,
    rgBerezinLiquidEdgeWeight, Complex.exp_zero]
  module

/-- The source factor on a pattern has the absolute Taylor majorant
`exp (ρ |P ∩ F₀|)` (Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgTorusPatternSourceMultiplier_norm_le {T : RGTorusShape}
    (P : RGTorusPattern T) (A : RGTorusEdgeOrbit T → ℂ)
    (F₀ : Finset (RGTorusEdgeOrbit T)) (ρ : ℝ)
    (hA : ∀ e ∈ P.1 ∩ F₀, ‖A e‖ ≤ ρ)
    (hzero : ∀ e ∈ P.1, e ∉ F₀ → A e = 0) :
    ‖rgTorusPatternSourceMultiplier P A‖ ≤
      Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ)) := by
  classical
  unfold rgTorusPatternSourceMultiplier
  rw [norm_prod]
  have hprod : (∏ e ∈ P.1, ‖Complex.exp (A e)‖) =
      ∏ e ∈ P.1 ∩ F₀, ‖Complex.exp (A e)‖ := by
    symm
    apply Finset.prod_subset (Finset.inter_subset_left)
    intro e he hnot
    have hf : e ∉ F₀ := fun hf => hnot (Finset.mem_inter.mpr ⟨he, hf⟩)
    simp [hzero e he hf]
  rw [hprod]
  have hTaylor :
      (∏ e ∈ P.1 ∩ F₀, ‖Complex.exp (A e)‖) ≤
        ∏ _e ∈ P.1 ∩ F₀, Real.exp ρ := by
    apply Finset.prod_le_prod₀
    · intro e he
      exact norm_nonneg _
    · intro e he
      exact (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (hA e he))
  calc
    (∏ e ∈ P.1 ∩ F₀, ‖Complex.exp (A e)‖) ≤
        ∏ _e ∈ P.1 ∩ F₀, Real.exp ρ := hTaylor
    _ = Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ)) := by
      rw [Finset.prod_const]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- The edge-factor product of a labelled pattern has modulus at most one. -/
theorem rgBerezinPatternEdgeProduct_norm_le_one {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ r, ‖y r‖ = 1) (P : RGTorusPattern T) :
    ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ ≤ 1 := by
  classical
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro e he
    exact norm_nonneg _
  · intro e he
    exact rgBerezinEdgeCoefficient_norm_le_one w y hy T e

/-- The thin/fat coefficient split converted to labelled Grassmann coefficients on the torus.
The support size in the exponent is the actual triangle support cardinality. -/
theorem rgTorusLabelledCoefficient_bounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (P : RGTorusPattern T),
        ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P‖ ≤
          rgFermionThinRate D β ^ (rgTorusPatternSupport P).card ∧
        ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P‖ ≤
          Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ))) := by
  classical
  obtain ⟨C⟩ := propFermionInputCoefficientSplitting D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT w y hy P
  constructor
  · rw [rgTorusLabelledThinCoefficient, norm_mul]
    have hcoeff : |C.torusThinPart T hT P| ≤
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
          (rgTorusPatternSize P : ℝ)) := by
      simpa [rgSplitCutoff] using C.torus_thin_bound T hT P
    have hprod := rgBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hrate :
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
          (rgTorusPatternSize P : ℝ)) =
          rgFermionThinRate D β ^ (rgTorusPatternSupport P).card := by
      rw [rgTorusPatternSupport_card]
      calc
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgTorusPatternSize P : ℝ)) =
            Real.exp (((2 * rgTorusPatternSize P : ℕ) : ℝ) *
              (-D.c₀ * Real.rpow β (2 / 5) / 2)) := by
                congr 1
                push_cast
                ring
        _ = Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2) ^
            (2 * rgTorusPatternSize P) := by rw [Real.exp_nat_mul]
        _ = rgFermionThinRate D β ^ (2 * rgTorusPatternSize P) := by
          simp [rgFermionThinRate]
    have hcoeff' :
        ‖((C.torusThinPart T hT P : ℝ) : ℂ)‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
            (rgTorusPatternSize P : ℝ)) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    calc
      ‖((C.torusThinPart T hT P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) *
            (rgTorusPatternSize P : ℝ)) * 1 :=
        mul_le_mul hcoeff' hprod (norm_nonneg _) (by positivity)
      _ = rgFermionThinRate D β ^ (rgTorusPatternSupport P).card := by
        rw [hrate]
        simp
  · rw [rgTorusLabelledFatCoefficient, norm_mul]
    have hcoeff := C.torus_fat_bound T hT P
    have hprod := rgBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hsize : (rgTorusPatternSize P : ℝ) ≤
        ((rgTorusPatternSupport P).card : ℝ) := by
      rw [rgTorusPatternSupport_card]
      simpa [Nat.mul_comm] using
        (show (rgTorusPatternSize P : ℝ) ≤
            ((rgTorusPatternSize P * 2 : ℕ) : ℝ) by
          exact_mod_cast (Nat.le_mul_of_pos_right (rgTorusPatternSize P)
            (by norm_num : 0 < 2)))
    have heps := D.epsilon_pos β hβ
    have hcoeff' :
        ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ ≤
          D.torusFatEnvelope β ξ T hT P := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    have hnonneg : 0 ≤ D.torusFatEnvelope β ξ T hT P :=
      (D.torus_envelopes_nonneg β hβ ξ hξ T hT P).2
    have hfactorNonneg : 0 ≤
        ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ := norm_nonneg _
    calc
      ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e‖ ≤
          D.torusFatEnvelope β ξ T hT P * 1 :=
        mul_le_mul hcoeff' hprod hfactorNonneg hnonneg
      _ ≤ Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ)) := by
        have henv := D.torus_fat_envelope β hβ ξ hξ T hT P
        calc
          D.torusFatEnvelope β ξ T hT P * 1 =
              D.torusFatEnvelope β ξ T hT P := by ring
          _ ≤ Real.exp (D.epsilon β * (rgTorusPatternSize P : ℝ)) := henv
          _ ≤ Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsize (le_of_lt heps))

/-- Partial torus clauses for `prop:fermion-input` (Proposition 4.6 [`prop:fermion-input`]). The certificate carries
the inherited fat geometry and rooted-count bounds. This result records the labelled coefficient,
pattern Taylor, pattern-source covariance, and separate free-source estimates. -/
abbrev propFermionInputTorusCoefficientSourceProperty {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) : Prop :=
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (P : RGTorusPattern T),
        ‖rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P‖ ≤
            rgFermionThinRate D β ^ (rgTorusPatternSupport P).card ∧
        ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P‖ ≤
            Real.exp (D.epsilon β * ((rgTorusPatternSupport P).card : ℝ))) ∧
      (∀ (T : RGTorusShape) (P : RGTorusPattern T)
        (A : RGTorusEdgeOrbit T → ℂ) (F₀ : Finset (RGTorusEdgeOrbit T)) (ρ : ℝ),
        (∀ e ∈ P.1 ∩ F₀, ‖A e‖ ≤ ρ) →
        (∀ e ∈ P.1, e ∉ F₀ → A e = 0) →
        ‖rgTorusPatternSourceMultiplier P A‖ ≤
          Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ))) ∧
      (∀ (T : RGTorusShape) (P : RGTorusPattern T),
        Differentiable ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
          rgTorusPatternSourceMultiplier P A)) ∧
      (∀ (T : RGTorusShape) (P : RGTorusPattern T)
        (A : RGTorusEdgeOrbit T → ℂ)
        (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ),
        rgTorusPatternSourceMultiplier P (rgTorusSourceShift A v t) =
          (if v ∈ rgTorusPatternSupport P then Complex.exp t else 1) *
            rgTorusPatternSourceMultiplier P A) ∧
      (∀ (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ),
        (∀ e, ‖A e‖ ≤ ρ) → 0 ≤ ρ → ρ ≤ 1 →
        rgBerezinFreeSourceVariationMass w y A ≤
          ((rgBerezinEdges (T := T)).card : ℝ) * (2 * ρ)) ∧
      (∀ (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (A : RGTorusEdgeOrbit T → ℂ),
        rgBerezinFreeSource T w y A - rgBerezinFreeSource T w y (fun _ => 0) =
          ∑ e ∈ rgBerezinEdges T,
            (rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)) •
              pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
                ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1))

theorem propFermionInputTorusCoefficientSourceClauses {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    propFermionInputTorusCoefficientSourceProperty D β hβ ξ hξ := by
  obtain ⟨C, hC⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  refine ⟨C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro T P A F₀ ρ hA hzero
    exact rgTorusPatternSourceMultiplier_norm_le P A F₀ ρ hA hzero
  · intro T P
    exact rgTorusPatternSourceMultiplier_entire P
  · intro T P A v t
    exact rgTorusPatternSourceMultiplier_shift_support P A v t
  · intro T w y hy A ρ hA hρ hρ1
    exact rgBerezinFreeSourceVariationMass_le w y hy A ρ hA hρ hρ1
  · intro T w y A
    exact rgBerezinFreeSource_sub_zero w y A

/-! ### Statement — torus coefficient/source helper

Lean statement, verbatim:

```lean
theorem propFermionInputTorusCoefficientSourceClauses {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    propFermionInputTorusCoefficientSourceProperty D β hβ ξ hξ
```

- R1–R4: `D : RGAdmissible Ξ`; the permitted β and ξ ranges are `hβ` and `hξ`.
- Uniform torus and unitary-twist quantifiers: the first conjunct quantifies `T`, `hT`, `y`, and
  `hy`; the thin and fat coefficient bounds use `rgTorusPatternSupport`.
- Source Taylor clause: the second conjunct quantifies a labelled torus pattern, a source set
  `F₀`, and `ρ`; it bounds the actual pattern multiplier on `P.1 ∩ F₀`.
- Entire source-factor clause: the third conjunct is `Differentiable ℂ` on the finite source
  function space.
- Pattern gauge clause: the fourth conjunct shifts exactly the orientation-labelled edge orbits
  incident to a quotient vertex and records their incidence count.
- Free-source O(ρ) clause: the fifth conjunct bounds the sum of coefficient norms over the full
  labelled edge-orbit set; the final conjunct identifies that variation in the Grassmann algebra.
- Fat geometry and rooted count: these are carried by the certificate `C` and its inherited
  `RGCoefficientSplitCertificate` fields.
- The node-level exact integral gauge covariance and scalar entireness are assembled in
  `propFermionInput` below.
-/

/-- Torus labelled formulation of Proposition 4.6 [`prop:fermion-input`]. The admissibility
conditions are exactly the R1–R4 data in `D`; the coefficient certificate is an existential
conclusion carrying the thin/fat bounds, geometric support restrictions, rooted counts, and
bulk compatibility. Edge sources live on orientation-labelled edge orbits, including parallel
directions on short tori. -/
theorem propFermionInput {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    propFermionInputTorusCoefficientSourceProperty D β hβ ξ hξ ∧
      (∀ (T : RGTorusShape) (P : RGTorusPattern T),
        (rgTorusPatternSupport P).card = 2 * rgTorusPatternSize P) ∧
      ((∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
          (A : RGTorusEdgeOrbit T → ℂ)
          (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ),
          rgBerezin D β hβ ξ hξ T hT w y hy (rgTorusSourceShift A v t) =
            Complex.exp t * rgBerezin D β hβ ξ hξ T hT w y hy A) ∧
        (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1),
          AnalyticOnNhd ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
            rgBerezin D β hβ ξ hξ T hT w y hy A) Set.univ)) := by
  refine ⟨propFermionInputTorusCoefficientSourceClauses D β hβ ξ hξ, ?_, ?_⟩
  · intro T P
    exact rgTorusPatternSupport_card P
  · constructor
    · intro T hT w y hy A v t
      exact rgBerezin_sourceShift D β hβ ξ hξ T hT w y hy A v t
    · intro T hT w y hy
      exact rgBerezin_entire_sources D β hβ ξ hξ T hT w y hy

/-! ### Statement — `prop:fermion-input`

Lean statement, verbatim:

```lean
theorem propFermionInput {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    propFermionInputTorusCoefficientSourceProperty D β hβ ξ hξ ∧
      (∀ (T : RGTorusShape) (P : RGTorusPattern T),
        (rgTorusPatternSupport P).card = 2 * rgTorusPatternSize P) ∧
      ((∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
          (A : RGTorusEdgeOrbit T → ℂ)
          (v : QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ),
          rgBerezin D β hβ ξ hξ T hT w y hy (rgTorusSourceShift A v t) =
            Complex.exp t * rgBerezin D β hβ ξ hξ T hT w y hy A) ∧
        (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
          (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1),
          AnalyticOnNhd ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
            rgBerezin D β hβ ξ hξ T hT w y hy A) Set.univ))
```

- R1–R4: `D : RGAdmissible Ξ`; the allowed β and auxiliary-parameter ranges are `hβ` and `hξ`.
- Volume and twist quantifiers: `T`, `hT`, and all unitary twists `y` (`hy`) occur in the
  coefficient/source clauses; gauge covariance and entireness are proved for every normalized
  twist `y 0 = 1`.
- Balanced connected support: `P : RGTorusPattern T` is the connected partial-matching carrier;
  the second conjunct gives the exact balance `|S(P)| = 2|P|`.
- Thin and fat coefficient bounds: the first conjunct supplies the labelled bounds after
  multiplying by the liquid edge factors; the existential `C` carries fat minimum size, fat
  geometry, rooted labelled counts, and common-bulk compatibility.
- Source Taylor factor: the first conjunct bounds the pattern source multiplier by
  `exp (ρ |P.1 ∩ F₀|)` when all other sources vanish.
- Vertex gauge covariance: the third conjunct's first clause is the exact source shift identity
  for the full `rgBerezin` integral.
- Entire source dependence: the third conjunct's second clause is `AnalyticOnNhd` of that scalar
  generating function on the complete finite source space; the first conjunct also gives the
  entire pattern source factor.
- Separate free-source nodes: the final two clauses of the first conjunct bound the labelled
  free-source variation linearly in `ρ` and identify the variation inside the Grassmann algebra.
- The definitions quantify only over the torus labelled objects in this module; planar bounds in
  the source proposition omit the `C/n` correction and are not asserted by this torus form.
-/

/-- The thin rate tends to zero, as required in the source (Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgFermionThinRate_tendsto_zero {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) : Tendsto (rgFermionThinRate D) atTop (nhds 0) := by
  have hp : 0 < (2 / 5 : ℝ) := by norm_num
  have hrpow : Tendsto (fun β : ℝ => Real.rpow β (2 / 5)) atTop atTop :=
    tendsto_rpow_atTop hp
  have hconst : -D.c₀ / 2 < 0 := by
    have hhalf : 0 < D.c₀ / 2 := div_pos D.c₀_pos (by norm_num)
    linarith
  have hscale : Tendsto (fun β : ℝ => (-D.c₀ / 2) * Real.rpow β (2 / 5))
      atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (l := atTop) hconst).2 hrpow
  have hfunc : (fun β : ℝ => Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2)) =
      fun β => Real.exp ((-D.c₀ / 2) * Real.rpow β (2 / 5)) := by
    funext β
    congr 1
    ring
  change Tendsto (fun β : ℝ => Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2))
    atTop (nhds 0)
  exact hfunc ▸ Real.tendsto_exp_atBot.comp hscale

end TiltedIsing.Impl.RG

end

