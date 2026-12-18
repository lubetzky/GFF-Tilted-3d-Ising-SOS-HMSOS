-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateModes
public import TiltedIsing.Impl.Reference.C3QuarticRealityGeometry
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import Mathlib.Tactic

/-! # Conjugate symmetries of the native Fourier UV weight -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters
open scoped BigOperators

/-- Relabel the finite retained pair carrier by a momentum and chirality symmetry. -/
@[expose] noncomputable def packet7C3ModeRelabel {c L : ℝ} (r : Equiv.Perm (ℤ × ℤ))
    (hr : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L) (κ : Equiv.Perm ℤˣ) :
    Equiv.Perm (Fin (irDim c L)) :=
  (irEquiv c L).symm.trans
    ((Equiv.prodCongr (r.subtypeEquiv (fun n => (hr n).symm)) κ).trans (irEquiv c L))

theorem packet7C3ModeRelabel_apply {c L : ℝ} (r : Equiv.Perm (ℤ × ℤ))
    (hr : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L) (κ : Equiv.Perm ℤˣ)
    (n : {n // n ∈ irModes c L}) (w : ℤˣ) :
    packet7C3ModeRelabel r hr κ (irEquiv c L (n,w)) =
      irEquiv c L (⟨r n.val, (hr n.val).2 n.property⟩,κ w) := by
  simp [packet7C3ModeRelabel]

theorem packet7C3ConjugateModes_phiMode {c L : ℝ} (r : Equiv.Perm (ℤ × ℤ))
    (hr : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L) (κ : Equiv.Perm ℤˣ)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    packet7C3ConjugateModes (packet7C3ModeRelabel r hr κ) (phiMode c L p n w) =
      (if p then (-1 : ℂ) else 1) • phiMode c L p (r n) (κ w) := by
  classical
  by_cases hn : n ∈ irModes c L
  · rw [phiMode, dite_eq_left hn, phiMode, dite_eq_left ((hr n).2 hn)]
    exact (packet7C3ConjugateModes_gen _ false _ _).trans (by simp only [packet7C3ModeRelabel_apply, Bool.false_eq_true, ite_false, phi])
  · simp [phiMode, hn, hr]

private theorem conjugateUVRestriction_eq_of_gens {m k : ℕ}
    (G : Alg m →ₐ[ℂ] Alg k) (S : Alg m →+* Alg m) (T : Alg k →+* Alg k)
    (hS : ∀ (a : ℂ) (V : Alg m), S (a • V) = star a • S V)
    (hT : ∀ (a : ℂ) (V : Alg k), T (a • V) = star a • T V)
    (h : ∀ i, T (G (gen i)) = G (S (gen i))) (V : Alg m) :
    T (G V) = G (S V) := by
  let F : Alg m →ₛₗ[starRingEnd ℂ] Alg k :=
    { __ := (T.comp G.toRingHom).toAddMonoidHom
      map_smul' := by intro a V; exact (congrArg T (map_smul G a V)).trans (hT a (G V)) }
  let H : Alg m →ₛₗ[starRingEnd ℂ] Alg k :=
    { __ := (G.toRingHom.comp S).toAddMonoidHom
      map_smul' := by intro a V; exact (congrArg G (hS a V)).trans (map_smul G (star a) (S V)) }
  have hAlg (a : ℂ) : T (G (algebraMap ℂ _ a)) = G (S (algebraMap ℂ _ a)) := by
    rw [show algebraMap ℂ (Alg m) a = a • 1 by simp [Algebra.smul_def],
      map_smul, map_one, hT, hS, map_smul, map_one, map_one, map_one]
  induction V using ExteriorAlgebra.induction with
  | algebraMap a => exact hAlg a
  | ι x =>
    have he : F.comp (ExteriorAlgebra.ι ℂ) = H.comp (ExteriorAlgebra.ι ℂ) := by
      apply (Pi.basisFun ℂ (Fin (4*m))).ext
      intro i
      simp only [LinearMap.comp_apply, Pi.basisFun_apply]
      change T (G (ExteriorAlgebra.ι ℂ (Pi.single i 1))) =
        G (S (ExteriorAlgebra.ι ℂ (Pi.single i 1)))
      exact h i
    exact LinearMap.congr_fun he x
  | mul X Y hX hY => simp only [map_mul, hX, hY]
  | add X Y hX hY => simp only [map_add, hX, hY]

theorem packet7C3ConjugateModes_restrict (b c L : ℝ)
    (r : Equiv.Perm (ℤ × ℤ)) (hb : ∀ n, r n ∈ irModes b L ↔ n ∈ irModes b L)
    (hc : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L) (κ : Equiv.Perm ℤˣ)
    (hcb : irModes c L ⊆ irModes b L) (V : Alg (irDim b L)) :
    packet7C3ConjugateModes (packet7C3ModeRelabel r hc κ) (gmt20NativeRestrictModes b c L V) =
      gmt20NativeRestrictModes b c L (packet7C3ConjugateModes (packet7C3ModeRelabel r hb κ) V) := by
  apply conjugateUVRestriction_eq_of_gens _ _ _ (packet7C3ConjugateModes_smul _)
    (packet7C3ConjugateModes_smul _)
  intro i
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
  · let u := (irEquiv b L).symm a
    have hφ : gen (phiIdx a p) = phiMode b L p u.1.val u.2 := by
      rw [phiMode, dite_eq_left u.1.property]
      change phi p a = phi p (irEquiv b L u)
      rw [show irEquiv b L u = a from (irEquiv b L).apply_symm_apply a]
    simp only [hφ, restrictModes_phiMode b c L hcb, packet7C3ConjugateModes_phiMode, map_smul]
  · have hx (a' : Fin (irDim b L)) :
        gmt20NativeRestrictModes b c L (gen (xiIdx a' p)) = 0 := by
      rw [← packet7C3UVRetainedGenerator_map, gen, ExteriorAlgebra.map_apply_ι,
        packet7C3UVRetainedGenerator, nativeUVRestrictGen, single_eq_basisFun,
        Module.Basis.constr_basis, dite_eq_right]
      · exact map_zero _
      · change ¬ 2*irDim b L+2*a'.val+(if p then 1 else 0) < 2*irDim b L
        omega
    rw [hx, map_zero]
    have he := packet7C3ConjugateModes_gen (packet7C3ModeRelabel r hb κ) true a p
    simp only [ite_true] at he
    rw [he, map_smul, hx, smul_zero]

/-- The four-mode representation makes both vertex symmetries preserve the
same momentum balance, including modes on which a cutoff vanishes. -/
theorem packet7C3UVVertex_eq_conservingSum (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
    gmt20NativeUVVertex P χ v g L N = (g / (L : ℂ)^6) •
      ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L, ∑ l ∈ irModes b L,
        if l = a - d + k then
          v.fourier (adaptedMode L a - adaptedMode L d) •
            (F true a 1 * F false d 1 * F true k (-1) * F false l (-1))
        else 0 := by
  classical
  intro b F
  unfold gmt20NativeUVVertex
  apply congrArg ((g / (L : ℂ)^6) • ·)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases hl : a - d + k ∈ irModes b L
  · rw [Finset.sum_eq_single_of_mem (a-d+k) hl (by intro l _ h; exact ite_eq_right h), ite_eq_left rfl]
  · have hzero : F false (a-d+k) (-1) = 0 := by simp [F, phiMode, hl]
    change _ • (F true a 1 * F false d 1 * F true k (-1) * F false (a-d+k) (-1)) = _
    rw [hzero, mul_zero, smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro l hl'
    exact ite_eq_right (fun (h : l = a - d + k) => hl (h ▸ hl'))

end TiltedIsing.Impl.Reference
