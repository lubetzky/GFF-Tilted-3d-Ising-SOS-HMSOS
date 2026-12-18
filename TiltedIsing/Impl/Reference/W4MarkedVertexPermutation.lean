-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedSymmetry
import TiltedIsing.Impl.Reference.PlaneLatticeFamily
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.RG.JetKernelTreeRetainedSigns
import TiltedIsing.Impl.RG.TruncatedExpectationExternal
import Mathlib.Tactic

/-! # Permuting the complete vertices in a marked contraction -/

public section
open Classical
namespace TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}

private theorem rolePerm (d : JetKernelOneStepColorDatum r) (σ : Equiv.Perm (Fin r))
    (c : FirstTreeFieldRole) :
    firstTreeRoleCount (jetKernelOneStepInputRole
      (f := fun i => d.degree (σ i) + 2) (e := d.retained ∘ σ) (fun i => d.selection (σ i))
      (fun i j => jetKernelOneStepColorRepresentative (d.color (σ i) j))) c =
    firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) c := by
  let A := jetKernelOneStepInputEnum (fun i => d.degree (σ i) + 2)
  let B := jetKernelOneStepInputEnum (fun i => d.degree i + 2)
  let e := A.symm.trans ((Equiv.sigmaCongrLeft (β := fun i => Fin (d.degree i + 2)) σ).trans B)
  apply Fintype.card_congr
  refine e.subtypeEquiv fun x => ?_
  obtain ⟨⟨i,j⟩, rfl⟩ := A.surjective x
  have hh : e (A ⟨i,j⟩) = B ⟨σ i,j⟩ := by
    dsimp only [e, Equiv.trans_apply]
    rw [A.symm_apply_apply]
    rfl
  rw [hh]
  unfold jetKernelOneStepInputRole
  rw [A.symm_apply_apply, B.symm_apply_apply]

private noncomputable def permDatum (σ : Equiv.Perm (Fin r)) (d : JetKernelOneStepColorDatum r) :
    JetKernelOneStepColorDatum r where
  arity_pos := d.arity_pos
  degree := d.degree ∘ σ
  retained := d.retained ∘ σ
  selection i := d.selection (σ i)
  color i := d.color (σ i)
  balanced := (rolePerm d σ _).trans (d.balanced.trans (rolePerm d σ _).symm)
  nonconstant := d.nonconstant.trans_eq (rolePerm d σ _).symm
  even i := d.even (σ i)

private theorem permDatum_inv (σ : Equiv.Perm (Fin r)) (d : JetKernelOneStepColorDatum r) :
    permDatum σ.symm (permDatum σ d) = d := by
  change permDatum (σ.symm.trans σ) d = d
  rw [Equiv.symm_trans_self]
  rfl

private theorem datumSlot (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (j : Fin (d.family.words i).length) :
    blockKind ((slotEnum d.pairs d.external).symm ((d.family.words i).get j)) =
      roleKind (if Fin.cast (d.length i) j ∈ (d.selection i).val then .external
        else if (jetKernelOneStepColorRepresentative (d.color i (Fin.cast (d.length i) j))).1.val
          % 2 = 0 then .fastBlack else .fastWhite) := by
  let R := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let E := jetKernelOneStepInputEnum (fun i => d.degree i + 2)
  have hw : d.family.words i = List.ofFn (fun j : Fin (d.degree i + 2) =>
      (firstTreeBalancedRoleEnum R d.balanced).symm (E ⟨i, j⟩)) := List.map_ofFn
  have he : (d.family.words i).get j = (firstTreeBalancedRoleEnum R d.balanced).symm
      (E ⟨i, Fin.cast (d.length i) j⟩) := by
    rw [List.get_of_eq hw j]
    exact List.getElem_ofFn _
  rw [he]
  refine (blockKind_balancedRoleEnum_symm R d.balanced (E ⟨i, Fin.cast (d.length i) j⟩)).trans ?_
  unfold R jetKernelOneStepInputRole
  rw [E.symm_apply_apply]

private noncomputable def vertexWords {N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (σ : Equiv.Perm (Fin r)) : GaussianOccurrenceFamily (Fin r) N where
  words := a.words ∘ σ
  owner := σ.symm ∘ a.owner
  support i j hj := by simp only [Function.comp_apply, a.support (σ i) j hj, Equiv.symm_apply_apply]
  partition := by
    refine List.Perm.trans ?_ a.partition
    rw [← List.map_map]
    apply List.Perm.flatten
    apply List.Perm.map
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map σ.injective)
      (Finset.sort_nodup _ _)).mpr
    intro i
    simpa only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and, iff_true] using σ.surjective i

private theorem vertexCumulant [Nonempty (Fin r)]
    (a b : GaussianOccurrenceFamily (Fin r) (q + q + n)) (σ : Equiv.Perm (Fin r))
    (u v : Equiv.Perm (Fin q)) (w : Equiv.Perm (Fin n))
    (hw : ∀ i, (b.words i).map (slotPerm u v w) = a.words (σ i))
    (ha : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      (w.sign : ℂ) * renormalizedVertexCumulant b (C.submatrix u v) := by
  have hb (i) : Even (b.words i).length := by
    simpa only [← hw i, List.length_map] using ha (σ i)
  let E := renormalizedExternalVectors n
  let X := gaussianPhysicalSourceVectors (id : Fin q → Fin q) id E
  have hc (i j) : Commute (a.insertion X i) (a.insertion X j) := by
    rw [a.insertion_eq X i]
    exact completeEvenVertex_commute _ (ha i) _
  have hx : X ∘ slotPerm u v w = gaussianPhysicalSourceVectors u v (E ∘ w) := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;>
        simp only [Function.comp_apply, X, slotPerm_black, slotPerm_white,
          gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right, id_eq]
    · simp [X, slotPerm_retained, gaussianPhysicalSourceVectors]
  have hi : a.insertion X ∘ σ = b.insertion (gaussianPhysicalSourceVectors u v (E ∘ w)) := by
    rw [← hx]
    funext i
    simp only [GaussianOccurrenceFamily.insertion, Function.comp_apply, ← hw i, List.map_map]
    rfl
  have he : ExteriorAlgebra.ιMulti ℂ n (E ∘ w) = (w.sign : ℂ) • ExteriorAlgebra.ιMulti ℂ n E := by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using
      (ExteriorAlgebra.ιMulti ℂ n).map_perm E w
  unfold renormalizedVertexCumulant
  rw [← referenceUV_gaussianCovarianceJointCumulant_permute C (a.insertion X) hc σ, hi,
    b.physical_cumulant u v (E ∘ w) C hb,
    b.physical_cumulant id id E (C.submatrix u v) hb, Matrix.submatrix_id_id, he]
  simp only [map_smul, smul_eq_mul]
  ring

private theorem vertexAlternating {s q' n' : ℕ} {L X : Type}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (b : GaussianOccurrenceFamily (Fin (s + 1)) (q' + q' + n'))
    (σ : Equiv.Perm (Fin (s + 1))) (g : L × X → L × X → ℂ)
    (F : Fin (s + 1) → List (L × X) → ℂ) (ha : ∀ i, Even (a.words i).length)
    (hq : q' = q) (hn : n' = n) (hl : ∀ i, (b.words i).length = (a.words (σ i)).length)
    (hp : ∀ i (j : Fin (b.words i).length),
      blockKind ((slotEnum q' n').symm ((b.words i).get j)) =
      blockKind ((slotEnum q n).symm ((a.words (σ i)).get (Fin.cast (hl i) j)))) :
    HEq (jetKernelOneStepAlternatingContraction b g
      (fun i β x => F (σ i) (List.ofFn fun j => (β j, x j))))
      (jetKernelOneStepAlternatingContraction a g
        (fun i β x => F i (List.ofFn fun j => (β j, x j)))) := by
  subst q'
  subst n'
  obtain ⟨u,v,w,h⟩ := exists_relabelledFamily_of_pattern (vertexWords a σ) b hl hp
  have hw (i) : (b.words i).map (slotPerm u v w) = a.words (σ i) := by
    rw [h]
    simp [relabelledFamily, firstTreeOccurrenceRelabel, vertexWords]
  let zπ := (finSumFinEquiv.symm.trans (u.sumCongr v)).trans finSumFinEquiv
  let A := jetKernelOneStepNormalizedContraction a g
    (fun i β x => F i (List.ofFn fun j => (β j, x j)))
  let B := jetKernelOneStepNormalizedContraction b g
    (fun i β x => F (σ i) (List.ofFn fun j => (β j, x j)))
  have hN : jetKernelOneStepDatumNormalization b = jetKernelOneStepDatumNormalization a := by
    unfold jetKernelOneStepDatumNormalization
    congr 1
    exact Fintype.prod_equiv σ _ _ fun i => by rw [hl]
  have hAB : A = fun β x => (w.sign : ℂ) * B (β ∘ w) (x ∘ w) := by
    funext β x
    unfold A B jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    rw [hN, mul_left_comm (w.sign : ℂ)]
    apply congrArg (jetKernelOneStepDatumNormalization a * ·)
    rw [← tsum_mul_left]
    conv_rhs => rw [← (Equiv.arrowCongr zπ.symm (Equiv.refl (L × X))).tsum_eq]
    apply tsum_congr
    intro z
    have hz : Equiv.arrowCongr zπ.symm (Equiv.refl (L × X)) z = z ∘ zπ := rfl
    rw [hz]
    have hC : jetKernelOneStepCovariance g (z ∘ zπ) =
        (jetKernelOneStepCovariance g z).submatrix u v := by
      apply Matrix.ext
      intro i j
      simp only [jetKernelOneStepCovariance, Matrix.submatrix_apply, Function.comp_apply, zπ,
        Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
    have hO : jetKernelOneStepOccurrences (z ∘ zπ) (β ∘ w) (x ∘ w) =
        jetKernelOneStepOccurrences z β x ∘ slotPerm u v w := by
      funext k
      refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;>
          simp only [jetKernelOneStepOccurrences, Function.comp_apply, slotPerm_black,
            slotPerm_white, Fin.append_left, zπ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      · simp [jetKernelOneStepOccurrences, slotPerm_retained]
    rw [hC, vertexCumulant a b σ u v w hw ha, mul_left_comm (w.sign : ℂ), hO]
    apply congrArg (· * ((w.sign : ℂ) * renormalizedVertexCumulant b
      ((jetKernelOneStepCovariance g z).submatrix u v)))
    unfold jetKernelOneStepInputProduct
    symm
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    let y := jetKernelOneStepOccurrences z β x
    change F (σ i) (List.ofFn ((y ∘ slotPerm u v w) ∘ (b.words i).get)) =
      F (σ i) (List.ofFn (y ∘ (a.words (σ i)).get))
    rw [← List.map_ofFn, List.ofFn_get, ← List.map_ofFn, List.ofFn_get, ← List.map_map, hw]
  apply heq_of_eq
  change jetKernelOneStepAlternating B = jetKernelOneStepAlternating A
  rw [hAB]
  symm
  exact funext fun β => funext fun x => jetKernelTree_alternating_retained_reindex B β x w

private noncomputable def wordEval {m : ℕ} (K : JetKernel p) (c : Fin m → Bool)
    (l : List (JetLeg × ℤ × ℤ)) : ℂ :=
  if h : l.length = m then
    if ∀ j, (l.get (Fin.cast h.symm j)).1.1.val % 2 = 0 ↔ c j = true then
      K.value m (fun j => (l.get (Fin.cast h.symm j)).1) (fun j => (l.get (Fin.cast h.symm j)).2)
    else 0
  else 0

private theorem wordEval_ofFn {m : ℕ} (K : JetKernel p) (c : Fin m → Bool) (h : n = m)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (if ∀ j, (α j).1.val % 2 = 0 ↔ c (Fin.cast h j) = true then K.value n α x else 0) =
      wordEval K c (List.ofFn fun j => (α j, x j)) := by
  subst m
  simp [wordEval, List.get_eq_getElem]

private theorem sectorCongr {m : ℕ}
    (F : (Fin m → JetLeg) → (Fin m → ℤ × ℤ) → ℂ)
    (G : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (ha hs ht ha' hs' ht') (h : m = n) (he : HEq F G) :
    JetKernel.oneStepSector p m F ha hs ht = JetKernel.oneStepSector p n G ha' hs' ht' := by
  subst m
  cases he
  rfl

private theorem oneStepColorContraction_permute {s : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (s + 1)) (σ : Equiv.Perm (Fin (s + 1)))
    (K : Fin (s + 1) → JetKernel p) :
    JetKernel.oneStepColorContraction g _ (permDatum σ d) (K ∘ σ) =
      JetKernel.oneStepColorContraction g _ d K := by
  let b := permDatum σ d
  have hq : b.pairs = d.pairs := rolePerm d σ _
  have hn : b.external = d.external := rolePerm d σ _
  have hl (i) : (b.family.words i).length = (d.family.words (σ i)).length :=
    (b.length i).trans (d.length (σ i)).symm
  have hm (e : JetKernelOneStepColorDatum (s + 1)) (J : Fin (s + 1) → JetKernel p) :
      jetKernelOneStepMaskedInput e.family e.mask J =
        fun i α x => wordEval (J i) (e.color i) (List.ofFn fun j => (α j,x j)) := by
    funext i α x
    rw [← wordEval_ofFn (J i) (e.color i) (e.length i) α x]
    unfold jetKernelOneStepMaskedInput JetKernelOneStepColorDatum.mask
    split_ifs <;> rfl
  unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
  refine sectorCongr _ _ _ _ _ _ _ _ hn ?_
  rw [hm, hm]
  refine vertexAlternating d.family b.family σ g.value (fun i => wordEval (K i) (d.color i))
    (fun i => (d.length i).symm ▸ d.even i) hq hn hl ?_
  intro i j
  exact (datumSlot b i j).trans (datumSlot d (σ i) (Fin.cast (hl i) j)).symm

/-- The marked symbol sum is independent of the marked vertex at each branching order. -/
theorem markedContractionSymmetric (g : JetKernelOneStepPairingData p) (J V : JetKernel p)
    (d : ℕ) (β : Fin (d + 2) → Fin 4) (q : Fin (d + 2) → ℝ × ℝ) :
    MarkedContractionSymmetric g J V d β q := by
  intro t i
  let σ := Equiv.swap (0 : Fin (t + 2)) i
  let e : Equiv.Perm (JetKernelOneStepColorDatum (t + 2)) :=
    ⟨permDatum σ, permDatum σ.symm, permDatum_inv σ, permDatum_inv σ.symm⟩
  refine (e.tsum_eq _).symm.trans (tsum_congr ?_)
  intro a
  let K : Fin (t + 2) → JetKernel p := fun v => if v = 0 then J else V
  have h : (fun v => if v = i then J else V) = K ∘ σ := by
    funext v
    simp only [K, Function.comp_apply, σ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  change (JetKernel.oneStepColorContraction g _ (permDatum σ a)
    (fun v => if v = i then J else V)).symbol _ β q = _
  rw [h, oneStepColorContraction_permute]

/-- Group the canonical marked series by order, using the root as the marked input. -/
theorem hasSum_markIx_of_summable (G : ℕ → JetKernelOneStepPairingData p) (k : ℕ)
    (J V : JetKernel p) (d : ℕ) (β : Fin (d + 2) → Fin 4) (q : Fin (d + 2) → ℝ × ℝ)
    (hsum : Summable (fun m : MarkIx (jetKernelCanonicalIntegration G) k =>
      (markedTerm (jetKernelCanonicalIntegration G) k V J m).symbol (d + 1) β q)) :
    HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) * wickFibreValue (G k) (markedKernel J V) β q r)
      (∑' m : MarkIx (jetKernelCanonicalIntegration G) k,
        (markedTerm (jetKernelCanonicalIntegration G) k V J m).symbol (d + 1) β q) :=
  hasSum_markIx_of_symmetric G k J V d β q hsum (markedContractionSymmetric (G k) J V d β q)

end TiltedIsing.Impl.Reference.Packet7R1
