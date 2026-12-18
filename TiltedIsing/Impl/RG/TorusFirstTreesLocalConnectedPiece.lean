-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLocalPieces
public import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import Mathlib.Tactic

/-! # The locally gauged connected cumulant on a fixed finite chart -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped FirstSourceGaussianBanach

/-- The reflected mode lattice of an admissible torus sequence also
escapes every bounded set of periods. -/
@[expose] noncomputable def torusFirstTreesAdmissibleModeTorusFamily
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop) : FirstStepTorusFamily where
  lattice n := torusFirstStepModePeriodLattice (T n)
  finiteQuotient n := torusFirstStepModeQuotientFintype (T n)
  periodsEscape := by
    intro R
    obtain ⟨N, hN⟩ := (torusFirstTreesAdmissibleTorusFamily D T hT hscale).periodsEscape R
    refine ⟨N, fun n hn γ hγ => ?_⟩
    obtain ⟨z, hz, he⟩ := AddSubgroup.mem_map.mp γ.property
    have hne : (⟨z, hz⟩ : rgPeriodLattice (T n).basis) ≠ 0 := by
      intro h
      have h0 : z = 0 := congrArg Subtype.val h
      apply hγ
      apply Subtype.ext
      rw [← he, h0]
      exact map_zero _
    have h := hN n hn ⟨z,hz⟩ hne
    rw [← he]
    simpa [torusFirstStepModeCoordinates, momentumNorm] using h

/-- The original colour-tagged field in a finite local chart. -/
@[expose] noncomputable def torusFirstTreesLocalConnectedField {n d : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (F : HexCoord → ℂ) (x : Fin n × Bool) : GeneratorSpace n × GeneratorSpace d :=
  if x.2 then (whiteVector x.1, fun j =>
    if (out j).2 then -(rB : ℂ) * F ((out j).1 - site x.1) else 0)
  else (blackVector x.1, fun j =>
    if (out j).2 then 0 else (rW : ℂ) * F (site x.1 - (out j).1))

private theorem localConnectedField_tendsto {n d : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (F : ℕ → HexCoord → ℂ) (f : HexCoord → ℂ)
    (hf : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (f x))) (x : Fin n × Bool) :
    Tendsto (fun m => torusFirstTreesLocalConnectedField site out rB rW (F m) x) atTop
      (𝓝 (torusFirstTreesLocalConnectedField site out rB rW f x)) := by
  unfold torusFirstTreesLocalConnectedField
  by_cases hx : x.2 = true
  · simp only [hx, ite_true]
    apply tendsto_const_nhds.prodMk_nhds
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : (out j).2 = true
    · simp only [hj, ite_true]
      exact tendsto_const_nhds.mul (hf ((out j).1-site x.1))
    · simp only [hj, ite_false]
      exact tendsto_const_nhds
  · simp only [hx, ite_false]
    apply tendsto_const_nhds.prodMk_nhds
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : (out j).2 = true
    · simp only [hj, ite_true]
      exact tendsto_const_nhds
    · simp only [hj, ite_false]
      exact tendsto_const_nhds.mul (hf (site x.1-(out j).1))

/-- The weighted paired word for one original vertex in a local chart. -/
@[expose] noncomputable def torusFirstTreesLocalConnectedInput {n d : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (word : List (Fin n × Bool)) (coef : ℂ) (external : HexCoord → ℂ) :
    GaussianExternalAlgebra n d :=
  coef • ((word.map fun x =>
    ExteriorAlgebra.ι ℂ (torusFirstTreesLocalConnectedField site out rB rW external x))).prod

set_option backward.isDefEq.respectTransparency false in
private theorem localConnectedInput_tendsto {n d : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (word : List (Fin n × Bool)) (coef : ℕ → ℂ) (c : ℂ)
    (hc : Tendsto coef atTop (𝓝 c)) (ext : ℕ → HexCoord → ℂ) (e : HexCoord → ℂ)
    (he : ∀ x, Tendsto (fun m => ext m x) atTop (𝓝 (e x))) :
    Tendsto (fun m => torusFirstTreesLocalConnectedInput site out rB rW word (coef m) (ext m))
      atTop (𝓝 (torusFirstTreesLocalConnectedInput site out rB rW word c e)) := by
  have hι : Continuous (ExteriorAlgebra.ι ℂ :
      GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GaussianExternalAlgebra n d) :=
    LinearMap.continuous_of_finiteDimensional _
  unfold torusFirstTreesLocalConnectedInput
  apply hc.smul
  exact tendsto_list_prod word fun x _ => hι.continuousAt.tendsto.comp
    (localConnectedField_tendsto site out rB rW ext e he x)

/-- One connected contribution in a finite chart. The word records each
original field in its paired order. The two possible external labels
are the actual physical colours, with the sign of the black external
field in the signed covariance convention. -/
@[expose] noncomputable def torusFirstTreesLocalConnectedPiece {n d r : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (word : Fin r → List (Fin n × Bool)) (coef : Fin r → ℂ)
    (fast external : HexCoord → ℂ) (U : Finset (Fin (2*d))) : ℂ :=
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => fast (site i - site j)
  let X i := torusFirstTreesLocalConnectedInput site out rB rW (word i) (coef i) external
  (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X)

set_option backward.isDefEq.respectTransparency false in
private theorem localConnectedPiece_tendsto {n d r : ℕ}
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (word : Fin r → List (Fin n × Bool)) (coef : ℕ → Fin r → ℂ) (c : Fin r → ℂ)
    (hc : ∀ i, Tendsto (fun m => coef m i) atTop (𝓝 (c i)))
    (fast ext : ℕ → HexCoord → ℂ) (f e : HexCoord → ℂ)
    (hf : ∀ x, Tendsto (fun m => fast m x) atTop (𝓝 (f x)))
    (he : ∀ x, Tendsto (fun m => ext m x) atTop (𝓝 (e x))) (U : Finset (Fin (2*d))) :
    Tendsto (fun m => torusFirstTreesLocalConnectedPiece site out rB rW word (coef m) (fast m) (ext m) U)
      atTop (𝓝 (torusFirstTreesLocalConnectedPiece site out rB rW word c f e U)) := by
  let M (g : HexCoord → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => g (site i - site j)
  let X (k : Fin r → ℂ) (F : HexCoord → ℂ) (i : Fin r) :=
    torusFirstTreesLocalConnectedInput site out rB rW (word i) (k i) F
  have hM : Tendsto (fun m => M (fast m)) atTop (𝓝 (M f)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hf (site i - site j)
  have hX : Tendsto (fun m => X (coef m) (ext m)) atTop (𝓝 (X c e)) :=
    tendsto_pi_nhds.mpr fun i =>
      localConnectedInput_tendsto site out rB rW (word i) _ _ (hc i) ext e he
  let result (p : Matrix (Fin n) (Fin n) ℂ × (Fin r → GaussianExternalAlgebra n d)) :=
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant p.1 p.2)
  change Tendsto (result ∘ fun m => (M (fast m), X (coef m) (ext m))) atTop
    (𝓝 (result (M f, X c e)))
  have hr : Continuous result := torusFirstTrees_continuous_connectedCoefficient U
  exact hr.continuousAt.tendsto.comp (hM.prodMk_nhds hX)

/-- When the scalar vertex weights stabilize, the complete finite
piece converges uniformly in every unitary boundary character.
Only the finitely many fast and external displacements of this piece
enter the proof (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_localConnectedPiece_uniform {n d r : ℕ}
    (D : TorusFirstStepCutoff) (T : FirstStepTorusFamily)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (word : Fin r → List (Fin n × Bool)) (coef : ℕ → Fin r → ℂ) (limit : Fin r → ℂ)
    (hcoef : ∀ᶠ n in atTop, coef n = limit) (U : Finset (Fin (2*d)))
    (ε : ℝ) (hε : 0 < ε) :
    let fast := firstIntegrationFastKernel D.cutoff
    let ext := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0
    ∃ N : ℕ, ∀ m ≥ N, ∀ θ : AddChar (T.lattice m) ℂ, (∀ p, ‖θ p‖ = 1) →
      ‖torusFirstTreesLocalConnectedPiece site out rB rW word (coef m)
          (firstStepTwistedImageSum (T.lattice m) θ fast)
          (firstStepTwistedImageSum (T.lattice m) θ ext) U -
        torusFirstTreesLocalConnectedPiece site out rB rW word limit fast ext U‖ < ε := by
  intro fast ext
  let val (m : ℕ) (θ : AddChar (T.lattice m) ℂ) :=
    torusFirstTreesLocalConnectedPiece site out rB rW word (coef m)
      (firstStepTwistedImageSum (T.lattice m) θ fast)
      (firstStepTwistedImageSum (T.lattice m) θ ext) U
  let v₀ := torusFirstTreesLocalConnectedPiece site out rB rW word limit fast ext U
  let bad (m : ℕ) (θ : AddChar (T.lattice m) ℂ) := (∀ γ, ‖θ γ‖ = 1) ∧ ε ≤ ‖val m θ - v₀‖
  let τ (m : ℕ) : AddChar (T.lattice m) ℂ :=
    if h : ∃ θ, bad m θ then Classical.choose h else 1
  have hτ (m : ℕ) (γ : T.lattice m) : ‖τ m γ‖ = 1 := by
    by_cases h : ∃ θ, bad m θ
    · simpa [τ, h] using (Classical.choose_spec h).1 γ
    · simp [τ, h]
  let K (m : ℕ) := firstStepTwistedImageSum (T.lattice m) (τ m) fast
  let E (m : ℕ) := firstStepTwistedImageSum (T.lattice m) (τ m) ext
  have hK (x : HexCoord) : Tendsto (fun m => K m x) atTop (𝓝 (fast x)) :=
    torusFirstTrees_localKernelFactor_tendsto D T τ hτ (.fast x)
  have hE (x : HexCoord) : Tendsto (fun m => E m x) atTop (𝓝 (ext x)) :=
    torusFirstTrees_localKernelFactor_tendsto D T τ hτ (.external 0 x)
  have hcoef' (i : Fin r) : Tendsto (fun m => coef m i) atTop (𝓝 (limit i)) :=
    tendsto_const_nhds.congr' (hcoef.mono fun _ h => congrFun h.symm i)
  have hv : Tendsto (fun m => val m (τ m)) atTop (𝓝 v₀) :=
    localConnectedPiece_tendsto site out rB rW word coef limit hcoef' K E fast ext hK hE U
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  refine ⟨N, fun m hm θ hθ => ?_⟩
  change ‖val m θ - v₀‖ < ε
  by_contra! hbad
  have h : ∃ θ, bad m θ := ⟨θ,hθ,hbad⟩
  have h' : bad m (τ m) := by simpa only [τ, dif_pos h] using Classical.choose_spec h
  exact (not_lt_of_ge h'.2) (by simpa only [dist_eq_norm] using hN m hm)

end TiltedIsing.Impl.RG
