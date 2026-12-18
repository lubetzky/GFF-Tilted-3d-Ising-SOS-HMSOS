-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalFiniteResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Local readouts on the retained Taylor shell

The centered samples and the quartic sample depend only on their external
mode pairs. This transports the exact Taylor split to the readouts used
by the recursion and GMT20 Appendix B.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {m : ℕ}

/-- The generator indices that survive the external mode projection. -/
def retainedPhiIndices (S : Finset (Fin m)) : Finset (Fin (4 * m)) :=
  S.biUnion fun a => {phiIdx a false, phiIdx a true}

private theorem project_gen (S : Finset (Fin m)) (i : Fin (4 * m)) :
    projectPureLocalModes S (gen i) =
      if i ∈ retainedPhiIndices S then gen i else 0 := by
  classical
  by_cases hi : i.val < 2 * m
  · let a : Fin m := ⟨i.val / 2, by omega⟩
    have ha : ∃ p : Bool, i = phiIdx a p := by
      refine ⟨decide (i.val % 2 = 1), Fin.ext ?_⟩
      by_cases h : i.val % 2 = 1 <;> simp [phiIdx, a, h] <;> omega
    obtain ⟨p, hp⟩ := ha
    have hmem : phiIdx a p ∈ retainedPhiIndices S ↔ a ∈ S := by
      cases p <;> simp [retainedPhiIndices, phiIdx_inj]
    rw [hp, ← show phi p a = gen (phiIdx a p) from rfl, projectPureLocalModes_phi]
    simp only [hmem]
  · have hmem : i ∉ retainedPhiIndices S := by
      intro h
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h <;> subst i <;> simp [phiIdx] at hi <;> omega
    have hsplit : splitModeGen m (Pi.single i 1) = 0 := by
      rw [← Pi.basisFun_apply, splitModeGen, Module.Basis.constr_basis, dif_neg hi]
    simp only [projectPureLocalModes, AlgHom.comp_apply, gen, ExteriorAlgebra.map_apply_ι,
      hsplit, map_zero, if_neg hmem]

private theorem project_basis (S : Finset (Fin m)) (T : Finset (Fin (4 * m))) :
    projectPureLocalModes S (basis m T) =
      if T ⊆ retainedPhiIndices S then basis m T else 0 := by
  classical
  rw [basis_eq_ιMulti_self, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  change (List.ofFn fun k : Fin T.card => projectPureLocalModes S
    (gen (T.orderEmbOfFin rfl k))).prod = _
  simp only [project_gen]
  by_cases h : T ⊆ retainedPhiIndices S
  · rw [if_pos h]
    congr 1
    apply congrArg List.ofFn
    funext k
    exact if_pos (h (T.orderEmbOfFin_mem rfl k))
  · rw [if_neg h]
    have hex : ∃ i ∈ T, i ∉ retainedPhiIndices S := by
      by_contra! h'
      exact h (fun {_} hi => h' _ hi)
    obtain ⟨i, hi, hbad⟩ := hex
    have hi' : i ∈ Set.range (T.orderEmbOfFin rfl) := by simpa using hi
    obtain ⟨k, hk⟩ := hi'
    apply List.prod_eq_zero
    exact List.mem_ofFn.mpr ⟨k, by rw [hk, if_neg hbad]⟩

/-- A retained coefficient is exactly the original coefficient, even for a
polynomial that also contains integrated generators. -/
theorem coord_projectPureLocalModes_of_subset (S : Finset (Fin m))
    (T : Finset (Fin (4 * m))) (hT : T ⊆ retainedPhiIndices S) (X : Alg m) :
    (basis m).coord T (projectPureLocalModes S X) = (basis m).coord T X := by
  classical
  have h : ((basis m).coord T).comp (projectPureLocalModes S).toLinearMap =
      (basis m).coord T := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, project_basis]
    by_cases hU : U ⊆ retainedPhiIndices S
    · rw [if_pos hU]
    · rw [if_neg hU, map_zero, coord_basis, if_neg (fun h => hU (by simpa [h] using hT))]
  exact LinearMap.congr_fun h X

/-- Retaining modes commutes with the field normalization, since every
surviving basis monomial keeps its degree. -/
theorem projectPureLocalModes_rescaleEven (S : Finset (Fin m)) (c : ℂ) (X : Alg m) :
    projectPureLocalModes S (rescaleEven c X) =
      rescaleEven c (projectPureLocalModes S X) := by
  classical
  have h : (projectPureLocalModes S).toLinearMap.comp (rescaleEven c) =
      (rescaleEven c).comp (projectPureLocalModes S).toLinearMap := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rescaleEven,
      Module.Basis.constr_basis, map_smul, project_basis]
    split_ifs <;> simp only [Module.Basis.constr_basis, smul_zero, map_zero]
  exact LinearMap.congr_fun h X

variable (c0 : ℝ)

/-- The two-point readout only uses its own retained momentum pair. -/
theorem twoPointKernel_projectPureLocalModes {L : ℝ} (S : Finset (Fin (irDim c0 L)))
    (V : Alg (irDim c0 L)) {n : ℤ × ℤ} (hn : n ∈ irModes c0 L) (w : ℤˣ)
    (hS : irEquiv c0 L (⟨n, hn⟩, w) ∈ S) :
    twoPointKernel c0 L (projectPureLocalModes S V) n w = twoPointKernel c0 L V n w := by
  classical
  simp only [twoPointKernel, dif_pos hn, pairCoeff, ← Module.Basis.coord_apply]
  rw [coord_projectPureLocalModes_of_subset]
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨_, hS, hi⟩

/-- The quartic readout only uses the two chiral pairs at the retained
corner `(0,0)`. -/
theorem quarticKernel_projectPureLocalModes {L : ℝ} (S : Finset (Fin (irDim c0 L)))
    (V : Alg (irDim c0 L)) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (hS : ∀ w, irEquiv c0 L (⟨(0, 0), h0⟩, w) ∈ S) :
    quarticKernel c0 L (projectPureLocalModes S V) = quarticKernel c0 L V := by
  classical
  simp only [quarticKernel, dif_pos h0, ← Module.Basis.coord_apply]
  rw [coord_projectPureLocalModes_of_subset]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Finset.mem_biUnion.mpr ⟨_, hS 1, by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨_, hS 1, by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨_, hS (-1), by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨_, hS (-1), by simp⟩

/-- All centered readouts survive projection when their four corner modes
are retained in both chiralities. -/
theorem finiteLocalValues_projectPureLocalModes {L : ℝ}
    (S : Finset (Fin (irDim c0 L))) (V : Alg (irDim c0 L))
    (h : ∀ n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c0 L, ∀ w, irEquiv c0 L (⟨n, hn⟩, w) ∈ S) :
    finiteLocalValues c0 L (projectPureLocalModes S V) = finiteLocalValues c0 L V := by
  have h2 (n : ℤ × ℤ)
      (hn : n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))) (w : ℤˣ) :
      twoPointKernel c0 L (projectPureLocalModes S V) n w = twoPointKernel c0 L V n w := by
    obtain ⟨hm, hs⟩ := h n hn
    exact twoPointKernel_projectPureLocalModes c0 S V hm w (hs w)
  obtain ⟨h0, hs⟩ := h (0, 0) (by simp)
  have h4 := quarticKernel_projectPureLocalModes c0 S V h0 hs
  unfold finiteLocalValues
  congr 1
  · funext w
    rw [h2 (0, 0) (by simp), h2 (-1, 0) (by simp), h2 (0, -1) (by simp),
      h2 (-1, -1) (by simp)]
  · funext w
    rw [h2 (0, 0) (by simp), h2 (-1, 0) (by simp), h2 (0, -1) (by simp),
      h2 (-1, -1) (by simp)]

/-- The four corner modes lie in the retained shell above a dyadic size
threshold. The threshold constant depends only on the infrared radius. -/
theorem minimalModes_mem_lowShellModes_of_dyadic_size {L : ℝ} (hc : 0 < c0)
    (hL : 0 < L) (k : ℕ) (hsize : (2 * Real.pi / c0) * 2 ^ k ≤ L)
    (n : ℤ × ℤ)
    (hn : n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))) :
    ∃ hm : n ∈ irModes c0 L, ∀ w, irEquiv c0 L (⟨n, hm⟩, w) ∈ lowShellModes c0 L k := by
  have hp : 0 < (2 : ℝ)^k := by positivity
  have hs : 2 * (Real.pi / L) ≤ c0 / 2 ^ k := by
    rw [le_div_iff₀ hp]
    have hh := (div_le_iff₀ hc).mp
      (show (2 * Real.pi * 2 ^ k) / c0 ≤ L by simpa [div_mul_eq_mul_div] using hsize)
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hL]
    linarith
  have hh : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hs' : 2 * (Real.pi / L) ≤ c0 :=
    hs.trans (div_le_self hc.le (one_le_pow₀ (by norm_num)))
  have hsq : 2 * (Real.pi / L)^2 < c0^2 := by
    nlinarith [sq_nonneg (Real.pi / L), mul_self_le_mul_self (by positivity : 0 ≤ 2 * (Real.pi / L)) hs']
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  refine ⟨minimalModes_mem c0 hL hc hsq n hn, fun w => ?_⟩
  simp only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply]
  apply le_trans _ hs
  unfold planeNorm
  rw [Real.sqrt_le_left (by positivity)]
  have he : (adaptedMode L n).1^2 + (adaptedMode L n).2^2 = 2 * (Real.pi / L)^2 := by
    rcases hn with rfl | rfl | rfl | rfl <;> simp [adaptedMode] <;> field_simp <;> ring
  rw [he]
  nlinarith [sq_nonneg (Real.pi / L)]

/-- At the dyadic size threshold, the actual next-step jets are the
finite readouts of the two signed Taylor terms. The vacuum factor
comes from the very same convergent connected series. -/
theorem pureLocalPotential_succ_readout_eq_taylorTrim_of_summable
    (P : GMT20Parameters) (hc : 0 < c0) (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hsize : (2 * Real.pi / c0) * 2 ^ (J + 1) ≤ L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Y : Algebra (taylorJetDim N))
    (hrep : restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (hSum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    let Z := siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.pureLocalStepCovariance c0 t J L)) Y
    let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
    let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
      finiteLocalValues c0 L (P.pureLocalPotential c0 t (J + 1) L) =
        finiteLocalValues c0 L
          (retainedTaylorJetReadout c0 L N J (taylorTrimLinear c0 L J true U) +
            retainedTaylorJetReadout c0 L N J (taylorTrimLinear c0 L J false U)) := by
  dsimp only
  obtain ⟨hvac, hpot⟩ := P.pureLocalPotential_succ_project_eq_taylorTrim_of_summable
    c0 hc t J hL hN hgrid hV Y hrep hSum
  refine ⟨hvac, ?_⟩
  rw [← finiteLocalValues_projectPureLocalModes c0 (lowShellModes c0 L (J + 1))
    (P.pureLocalPotential c0 t (J + 1) L) (minimalModes_mem_lowShellModes_of_dyadic_size
      c0 hc hL (J + 1) hsize), hpot]

end TiltedIsing.Impl.Reference.GMT20Parameters
