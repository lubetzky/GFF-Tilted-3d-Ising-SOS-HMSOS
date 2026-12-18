-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellIncomingWords
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Assembling signed outgoing words of the sampled action -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledShell_wedge_zero_of_dimension_lt
    {d k : ℕ} (h : 2 * d < k) (v : Fin k → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ k v = 0 := by
  apply (monomialBasis d).repr.injective
  ext S
  rw [map_zero, Finsupp.zero_apply]
  apply Reference.coord_ιMulti_eq_zero_of_card_ne
  have hcard := Finset.card_le_univ S
  rw [Fintype.card_fin] at hcard
  omega

private theorem sampledShell_positiveWedge {d k : ℕ} (v : Fin k → GeneratorSpace d)
    (h : k ≠ 0) : grassmannScalarPart d (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
  change (monomialBasis d).coord ∅ (ExteriorAlgebra.ιMulti ℂ k v) = 0
  exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by simpa only [Finset.card_empty] using h.symm)

private theorem sampledShell_wedge_cast {d k l : ℕ} (h : k = l)
    (v : Fin k → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ k v = ExteriorAlgebra.ιMulti ℂ l (v ∘ Fin.cast h.symm) := by
  subst l
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Regroup the positive output of the signed selections by the actual
ordered word. The vacuum word is subtracted, and only degrees that can
survive in the exterior algebra are retained. The signs are summed
within the word fibre before taking coefficient norms
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_outgoingWords_of_signedWedges
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] {d : ℕ}
    (f : I → ℕ) (hf : ∀ i, Even (f i))
    (word : (i : I) → Fin (f i) → JetLeg × Q[Γ]) (c : I → ℂ)
    (v : JetLeg × Q[Γ] → GeneratorSpace d) :
    let L := ∑ i, c i • ExteriorAlgebra.ιMulti ℂ (f i) (v ∘ word i)
    let hit (i : I) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      ∃ h : f i = 2 * (q.1.val + 1), word i ∘ Fin.cast h.symm = q.2
    let K (q : HmsosSampledShellAbsoluteWord Γ d) := ∑ i with hit i q, c i
    L - grassmannScalarPart d L • 1 = hmsosSampledShell_absoluteWordPolynomial Γ v K := by
  classical
  intro L hit K
  simp only [hmsosSampledShell_absoluteWordPolynomial, K, Finset.sum_filter, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [L, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let X := ExteriorAlgebra.ιMulti ℂ (f i) (v ∘ word i)
  let Y (q : HmsosSampledShellAbsoluteWord Γ d) :=
    ExteriorAlgebra.ιMulti ℂ (2 * (q.1.val + 1)) (v ∘ q.2)
  change c i • X - grassmannScalarPart d (c i • X) • 1 =
    ∑ q, (if hit i q then c i else 0) • Y q
  have hnone (hn : ∀ q, ¬ hit i q) :
      (∑ q, (if hit i q then c i else 0) • Y q) = 0 :=
    Finset.sum_eq_zero (fun q _ => by rw [ite_eq_right (hn q), zero_smul])
  by_cases h0 : f i = 0
  · rw [hnone (fun q ⟨h, _⟩ => by omega)]
    have hX : X = 1 :=
      (sampledShell_wedge_cast h0 _).trans (ExteriorAlgebra.ιMulti_zero_apply _)
    rw [hX, map_smul]
    have hone : grassmannScalarPart d 1 = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    rw [hone, smul_eq_mul, mul_one, sub_self]
  · have hscalar : grassmannScalarPart d (c i • X) = 0 := by
      rw [map_smul, sampledShell_positiveWedge (v ∘ word i) h0, smul_zero]
    rw [hscalar, zero_smul, sub_zero]
    by_cases hd : f i ≤ 2 * d
    · obtain ⟨k, hk⟩ := hf i
      let j : Fin d := ⟨k - 1, by omega⟩
      have hdegree : f i = 2 * (j.val + 1) := by dsimp [j]; omega
      let q : HmsosSampledShellAbsoluteWord Γ d := ⟨j, word i ∘ Fin.cast hdegree.symm⟩
      have hhit : hit i q := ⟨hdegree, rfl⟩
      have huniq (q' : HmsosSampledShellAbsoluteWord Γ d) (hq' : hit i q') : q' = q := by
        obtain ⟨h, hw⟩ := hq'
        obtain ⟨j', w'⟩ := q'
        have hj' : j' = j := Fin.ext (by dsimp only at h; omega)
        subst j'
        exact congrArg (Sigma.mk j) hw.symm
      rw [Finset.sum_eq_single q _ (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hhit]
      · congr 1
        exact sampledShell_wedge_cast hdegree (v ∘ word i)
      · intro q' _ hq'
        rw [ite_eq_right (fun h => hq' (huniq q' h)), zero_smul]
    · rw [hnone (fun q ⟨h, _⟩ => by have := q.1.isLt; omega)]
      change c i • ExteriorAlgebra.ιMulti ℂ (f i) (v ∘ word i) = 0
      rw [sampledShell_wedge_zero_of_dimension_lt (Nat.lt_of_not_ge hd), smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- If the signed outgoing coefficients are summed normally, the
resulting absolute-position row reads out as the actual next sampled
action. The source-independent active projection and rescaling can
be included in the site field table. Neither the definition nor the
identity recovers coefficients from the exterior polynomial
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.action_succ_eq_absoluteWords_of_orderRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (G : HmsosCanonicalSampledShells d) (V : Algebra d) (j : ℕ)
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (K : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hK : ∀ q, Summable (fun r => ‖K r q‖))
    (hL : Summable (fun r => ‖G.logOrder j (G.action V j) r‖))
    (hstep : ∀ r, let L := G.logOrder j (G.action V j) r
      L - grassmannScalarPart d L • 1 =
        hmsosSampledShell_absoluteWordPolynomial Γ v (K r)) :
    G.action V (j + 1) =
      hmsosSampledShell_absoluteWordPolynomial Γ v (fun q => ∑' r, K r q) := by
  classical
  let L := G.logOrder j (G.action V j)
  let Q : Algebra d →L[ℂ] Algebra d :=
    (LinearMap.id -
      (Algebra.linearMap ℂ (Algebra d)).comp (grassmannScalarPart d)).toContinuousLinearMap
  have hQ (V : Algebra d) : Q V = V - grassmannScalarPart d V • 1 := by
    change V - algebraMap ℂ (Algebra d) (grassmannScalarPart d V) = _
    rw [Algebra.algebraMap_eq_smul_one]
  change (∑' r, L r) - grassmannScalarPart d (∑' r, L r) • 1 = _
  rw [← hQ, Q.map_tsum hL.of_norm]
  simp_rw [hQ, hstep]
  unfold hmsosSampledShell_absoluteWordPolynomial
  rw [Summable.tsum_finsetSum (fun q _ => (hK q).of_norm.smul_const _)]
  exact Finset.sum_congr rfl fun q _ => (hK q).of_norm.tsum_smul_const _

end TiltedIsing.Impl.Transfer

end
