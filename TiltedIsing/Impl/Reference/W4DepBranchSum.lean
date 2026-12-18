-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepLabelChain
public import TiltedIsing.Impl.Reference.PlaneBranchSumFlav
import Mathlib.Tactic

/-! # The pre-trim identity of one branching order with vertex-dependent label families

`hasSum_branch_labels_pairs_flav` with the single kernel `V` and the single label family `(I, deg,
col, dirs, U)` replaced by per-vertex kernels `K v` and per-vertex label families
`(ι v, deg v, col v, dirs v, U v)`. The proof is that of `hasSum_branch_labels_pairs` (Fubini over
the pair `(label tuple, datum)` with the lattice and plane identities
`oneStepColorContraction_symbol_hasSum_datumTermDep`, `hasSum_datumTermQ_planeOutput_gen`,
`hasSum_datumTermQ_norm_gen`) followed by the flavour wrapper of `hasSum_branch_labels_pairs_flav`
(both sides vanish at a non-neutral output word). `hasSum_branch_labels_branching_flav_dep` is the
contraction of at least two vertices. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

section Hint

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (j : ℕ) {r : ℕ}
  {ι : Fin (r + 1) → Type*} (deg : ∀ v, ι v → ℕ)
  (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
  (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The finite mass of the placed history densities of the retained subsets of degree `m + 2` of
the tuples of neutral blocks, for vertex-dependent label families (the vertex-dependent version of
`PlaneHintAt`). -/
@[expose] def PlaneHintAtDep (gc : ℂ) (m : ℕ) (root : Fin (r + 1)) (factor : ℂ) : Prop :=
  ∀ ℓ : (∀ v, ι v),
    (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v))) →
    ∀ K : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
    K.degree = m + 2 →
    ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    Integrable (fun p : PlacedBlocks (fun v => deg v (ℓ v)) (fun _ => 0) ×
        (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
        (fun a => (col (K.pick (.inl a)).1 (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
        (fun a => (col (K.pick (.inr (.inl a))).1 (ℓ (K.pick (.inr (.inl a))).1)
          (K.pick (.inr (.inl a))).2).1)
        (fun v => dirs v (ℓ v)) H.1.val H.2.val
        (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct (fun v => U v (ℓ v))).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))

end Hint

section Master

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ) {r : ℕ}
  {ι : Fin (r + 1) → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
  (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
  (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The plane terms of all retained subsets of a tuple of incoming labels vanish at a non-neutral
output word, when every block is flavour neutral or has the zero coefficient (vertex-dependent
version of `planeTerm_eq_zero_of_not_neutral_output_labels`). -/
theorem planeTerm_eq_zero_of_not_neutral_output_labelsDep
    [hU : ∀ v ℓ, IsFiniteMeasure (U v ℓ).variation] {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0)
    (gc : ℂ) (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (c : ℕ → ℂ) (root : Fin (r + 1)) (factor : ℂ)
    (hint : PlaneHintAtDep B i j deg col dirs U gc m root factor)
    (hflav : ∀ (ℓ : (∀ v, ι v)) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v)) ∨ U v (ℓ v) = 0)
    (ℓ : (∀ v, ι v))
    (K : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v))) :
    planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v)) (fun v => U v (ℓ v))
      (fun v => dirs v (ℓ v)) α u root factor K = 0 := by
  by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v))
  · exact planeTerm_eq_zero_of_not_neutral_output (packet7C3SelectedChart B i) gc j hzn c
      (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K hall
      hα (fun hdeg => hint ℓ hall K hdeg)
  · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
    exact planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) gc j c
      (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K v₀
      ((hflav ℓ v₀).resolve_left hv₀)

/-- **The pre-trim identity of one branching order, vertex-dependent, restricted by the number of
contracted pairs, without the flavour neutrality of the output word.**  The sum over the tuples of
input labels (the label family at the vertex `v` is `ι v`) of the plane terms of the retained
subsets with `Q` pairs is the sum over the selection data with `Q` pairs of the symbols of the
canonical contractions with the input kernel `K v` at the vertex `v`.
PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hflav`, `hKflav` and the hypotheses of the
homogeneous `hasSum_branch_labels_pairs_flav`, which is the case `ι = fun _ => I`,
`K = fun _ => V`. -/
theorem hasSum_branch_labels_pairs_flav_dep (Q : ℕ → Prop) [DecidablePred Q] (hz : ‖z j‖ < 1)
    [hU : ∀ v ℓ, IsFiniteMeasure (U v ℓ).variation]
    (hdeg2 : ∀ v ℓ, 2 ≤ deg v ℓ) (hdeven : ∀ v ℓ, Even (deg v ℓ))
    (K : Fin (r + 1) → JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hKflav : ∀ v, (K v).ReferenceFlavorNeutral)
    (c : ℕ → ℂ)
    (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg v) (col v) (dirs v) (U v) j
      c (K v))
    (hsize : ∀ v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg v) (dirs v) (U v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : PlaneHintAtDep B i j deg col dirs U gc m root factor)
    (hflav : ∀ (ℓ : (∀ v, ι v)) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v)) ∨ U v (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : (∀ v, ι v) =>
      ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if Q K'.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
        else 0))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
          if Q K'.pairs then
            planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
              (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'
          else 0)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        if Q Dd.pairs then
          (JetKernel.oneStepColorContraction g (r + 1) Dd K).symbol (m + 1) α u
        else 0) := by
  by_cases hneut : ∑ k, referenceFlavorCharge (α k) = 0
  swap
  · subst hg
    have hlat := fun Dd : JetKernelOneStepColorDatum (r + 1) =>
      (JetKernel.oneStepColorContraction_referenceFlavorNeutral (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true j) Dd K hKflav).symbol_eq_zero
          α u hneut
    have hpl := planeTerm_eq_zero_of_not_neutral_output_labelsDep B i j deg col dirs U α u hneut
      gc hzn c root factor hint hflav
    simp only [hlat, hpl, Finset.sum_const_zero, tsum_zero, ite_self]
    exact hasSum_zero
  let F : JetKernelOneStepColorDatum (r + 1) → (∀ v, ι v) → ℂ := fun Dd ℓ =>
    if Q Dd.pairs then
      ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
        datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (ℓ v)) (fun v => U v (ℓ v))
          (fun v => dirs v (ℓ v)) α u Dd πin
    else 0
  have hi : ∀ Dd : JetKernelOneStepColorDatum (r + 1), HasSum (F Dd)
      (if Q Dd.pairs then
        (JetKernel.oneStepColorContraction g (r + 1) Dd K).symbol (m + 1) α u
      else 0) := by
    intro Dd
    by_cases hQ : Q Dd.pairs
    · simp only [F, if_pos hQ]
      exact oneStepColorContraction_symbol_hasSum_datumTermDep B i z j hz Dd K S hκ0 hρ hK hExact
        deg col dirs U c hInv hsize α u huA hcons g hg
    · simp only [F, if_neg hQ]
      exact hasSum_zero
  have hκ : ∀ (ℓ : (∀ v, ι v))
      (K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)))
      (hdeg : K'.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) k
        = 0 := by
    intro ℓ K' hdeg
    refine planeRetained_sum_eq_zero_of_neutral (packet7C3SelectedChart B i) _ _ ?_ ?_
    · rw [← hcons]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
    · rw [← hneut]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
  have hii : ∀ ℓ : (∀ v, ι v), HasSum (fun Dd => F Dd ℓ)
      (∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if Q K'.pairs then
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'
        else 0) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v))
    · exact hasSum_datumTermQ_planeOutput_gen Q (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg v (ℓ v)) (fun v => hdeg2 _ _) (fun v => hdeven _ _)
        (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) root factor hfactor
        (hint ℓ hall) hall (hκ ℓ) hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U v₀ (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd, F Dd ℓ = 0 := fun Dd => by
        simp only [F]
        split_ifs
        · exact Finset.sum_eq_zero fun πin _ =>
            datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c
              (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u Dd πin v₀
              h0
        · rfl
      have hP0 : ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
          (fun v => col v (ℓ v)),
          (if Q K'.pairs then
            planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
              (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'
          else 0) = 0 :=
        Finset.sum_eq_zero fun K' _ => by
          split_ifs
          · exact planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i)
              gc j c (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root
              factor K' v₀ h0
          · rfl
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  have hnorm : ∀ ℓ : (∀ v, ι v),
      HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        if Q Dd.pairs then
          ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
            ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (ℓ v))
              (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u Dd πin‖
        else 0)
      (∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if Q K'.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
        else 0) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v))
    · exact hasSum_datumTermQ_norm_gen Q (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg v (ℓ v)) (fun v => hdeg2 _ _) (fun v => hdeven _ _)
        (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) root factor hfactor
        (hint ℓ hall) hall (hκ ℓ) hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U v₀ (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd : JetKernelOneStepColorDatum (r + 1),
          (if Q Dd.pairs then
            ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
              ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (ℓ v))
                (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u Dd πin‖
          else 0) = 0 := fun Dd => by
        split_ifs
        · exact Finset.sum_eq_zero fun πin _ => by
            rw [datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c
              (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u Dd πin v₀
              h0, norm_zero]
        · rfl
      have hP0 : ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
          (fun v => col v (ℓ v)),
          (if Q K'.pairs then
            ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
              (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
          else 0) = 0 :=
        Finset.sum_eq_zero fun K' _ => by
          split_ifs
          · rw [planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) gc j c
              (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor
              K' v₀ h0, norm_zero]
          · rfl
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  let G : (∀ v, ι v) × JetKernelOneStepColorDatum (r + 1) → ℝ := fun p =>
    if Q p.2.pairs then
      ∑ πin : (∀ v, Equiv.Perm (Fin (p.2.degree v + 2))),
        ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col v (p.1 v))
          (fun v => U v (p.1 v)) (fun v => dirs v (p.1 v)) α u p.2 πin‖
    else 0
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun p => by
      simp only [G]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      · exact le_rfl)]
    refine ⟨fun ℓ => (hnorm ℓ).summable, ?_⟩
    have : (fun ℓ : (∀ v, ι v) => ∑' Dd : JetKernelOneStepColorDatum (r + 1), G (ℓ, Dd)) =
        fun ℓ => ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
            (fun v => col v (ℓ v)),
          if Q K'.pairs then
            ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
              (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
          else 0 :=
      funext fun ℓ => (hnorm ℓ).tsum_eq
    rw [this]
    exact hsumP
  have hF : Summable (fun p : (∀ v, ι v) × JetKernelOneStepColorDatum (r + 1) =>
      F p.2 p.1) := by
    refine Summable.of_norm_bounded hG fun p => ?_
    simp only [F, G]
    split_ifs
    · exact norm_sum_le _ _
    · simp
  have h1 := hF.hasSum.prod_fiberwise hii
  have h2 : HasSum (fun q : JetKernelOneStepColorDatum (r + 1) × (∀ v, ι v) => F q.1 q.2)
      (∑' p : (∀ v, ι v) × JetKernelOneStepColorDatum (r + 1), F p.2 p.1) :=
    (Equiv.hasSum_iff (f := fun q : JetKernelOneStepColorDatum (r + 1) × (∀ v, ι v) =>
      F q.1 q.2) (Equiv.prodComm (∀ v, ι v) (JetKernelOneStepColorDatum (r + 1)))).mp
      hF.hasSum
  have h3 := h2.prod_fiberwise hi
  rw [h3.tsum_eq]
  exact h1

end Master

section SelfBranching

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ) {r : ℕ}
  {ι : Fin (r + 1) → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
  (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
  (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The contracted part of the pre-trim identity for at least two incoming blocks, with
vertex-dependent label families and kernels, without the flavour neutrality of the output word
(`hasSum_branch_labels_branching_flav` for the master `hasSum_branch_labels_pairs_flav_dep`). -/
theorem hasSum_branch_labels_branching_flav_dep (hr : 1 ≤ r) (hz : ‖z j‖ < 1)
    [hU : ∀ v ℓ, IsFiniteMeasure (U v ℓ).variation]
    (hdeg2 : ∀ v ℓ, 2 ≤ deg v ℓ) (hdeven : ∀ v ℓ, Even (deg v ℓ))
    (K : Fin (r + 1) → JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hKflav : ∀ v, (K v).ReferenceFlavorNeutral)
    (c : ℕ → ℂ)
    (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg v) (col v) (dirs v) (U v) j
      c (K v))
    (hsize : ∀ v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg v) (dirs v) (U v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : PlaneHintAtDep B i j deg col dirs U gc m root factor)
    (hflav : ∀ (ℓ : (∀ v, ι v)) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v)) ∨ U v (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : (∀ v, ι v) =>
      ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
          0 < K'.pairs},
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
          (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
            0 < K'.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'.val)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        (JetKernel.oneStepColorContraction g (r + 1) Dd K).symbol (m + 1) α u) := by
  have hzero : ∀ (ℓ : (∀ v, ι v))
      (K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v))),
      ¬ 0 < K'.pairs → planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
        (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K' = 0 := fun ℓ K' hK' =>
    K'.planeTerm_eq_zero_of_pairs_eq_zero (packet7C3SelectedChart B i) gc j hr c _ _ _ α u root
      factor (Nat.eq_zero_of_not_pos hK')
  have hsub : ∀ (ℓ : (∀ v, ι v))
      (F : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) → ℝ),
      (∀ K', ¬ 0 < K'.pairs → F K' = 0) →
      ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
          0 < K'.pairs}, F K'.val = ∑ K', F K' := fun ℓ F hF => by
    rw [← sum_ite_eq_sum_subtype]
    exact Finset.sum_congr rfl fun K' _ => by
      by_cases hK' : 0 < K'.pairs
      · simp [hK']
      · simp [hK', hF K' hK']
  have hsumP' : Summable (fun ℓ : (∀ v, ι v) =>
      ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if (fun _ : ℕ => True) K'.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
        else 0) := by
    refine hsumP.congr fun ℓ => ?_
    simp only [ite_true]
    exact hsub ℓ (fun K' => ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
      (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖)
      (fun K' hK' => by rw [hzero ℓ K' hK', norm_zero])
  have h := hasSum_branch_labels_pairs_flav_dep B i z j deg col dirs U (fun _ => True) hz hdeg2
    hdeven K S hκ0 hρ hK hExact hKflav c hInv hsize α u huA hcons gc hzj hzn root factor hfactor
    hint hflav hsumP' g hg
  simp only [ite_true] at h
  convert h using 1
  funext ℓ
  have := sum_ite_eq_sum_subtype (fun K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
    (fun v => col v (ℓ v)) => 0 < K'.pairs) (fun K' => planeTerm (packet7C3SelectedChart B i) gc j
      c (fun v => col v (ℓ v)) (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K')
  rw [← this]
  exact Finset.sum_congr rfl fun K' _ => by
    by_cases hK' : 0 < K'.pairs
    · simp [hK']
    · simp [hK', hzero ℓ K' hK']

end SelfBranching

section Self

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {ι : Fin (0 + 1) → Type*} [∀ v, Countable (ι v)] (deg : ∀ v, ι v → ℕ)
  (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool) (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
  (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The contracted part of the pre-trim identity for a single incoming block, with a
vertex-dependent label family (one vertex), without the flavour neutrality of the output word
(`hasSum_branch_labels_self_flav` for `hasSum_branch_labels_pairs_flav_dep`). -/
theorem hasSum_branch_labels_self_flav_dep (hz : ‖z j‖ < 1)
    [hU : ∀ v ℓ, IsFiniteMeasure (U v ℓ).variation]
    (hdeg2 : ∀ v ℓ, 2 ≤ deg v ℓ) (hdeven : ∀ v ℓ, Even (deg v ℓ))
    (K : Fin (0 + 1) → JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s')
    (hExact : ∀ v, (K v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hKflav : ∀ v, (K v).ReferenceFlavorNeutral)
    (c : ℕ → ℂ)
    (hInv : ∀ v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg v) (col v) (dirs v) (U v) j
      c (K v))
    (hsize : ∀ v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg v) (dirs v) (U v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (0 + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : PlaneHintAtDep B i j deg col dirs U gc m root factor)
    (hflav : ∀ (ℓ : (∀ v, ι v)) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col v (ℓ v)) ∨ U v (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : (∀ v, ι v) =>
      ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
          0 < K'.pairs},
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
          (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : (∀ v, ι v) =>
        ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
            0 < K'.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'.val)
      (∑' a : JetKernelOneStepCanonicalSelfIndex,
        (JetKernel.oneStepCanonicalSelf g a (K 0)).symbol (m + 1) α u) := by
  have hsumP' : Summable (fun ℓ : (∀ v, ι v) =>
      ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if 0 < K'.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖
        else 0) := by
    refine hsumP.congr fun ℓ => ?_
    exact (sum_ite_eq_sum_subtype (fun K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
      (fun v => col v (ℓ v)) => 0 < K'.pairs) (fun K' =>
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
          (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'‖)).symm
  have hKV : K = fun _ => K 0 := funext fun v => by
    rw [show v = 0 from Fin.ext (by have := v.isLt; omega)]
  have hts : ∑' a : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf g a (K 0)).symbol (m + 1) α u =
      ∑' Dd : JetKernelOneStepColorDatum (0 + 1),
        if 0 < Dd.pairs then
          (JetKernel.oneStepColorContraction g (0 + 1) Dd K).symbol (m + 1) α u
        else 0 := by
    rw [tsum_ite_eq_tsum_subtype (fun Dd : JetKernelOneStepColorDatum (0 + 1) => 0 < Dd.pairs)
      (fun Dd => (JetKernel.oneStepColorContraction g (0 + 1) Dd K).symbol (m + 1) α u)]
    rw [hKV]
    exact selfIndexEquiv.tsum_eq (fun d : JetKernelOneStepSelfColorDatum =>
      (JetKernel.oneStepColorContraction g (0 + 1) d.val (fun _ => K 0)).symbol (m + 1) α u)
  have hlhs : ∀ ℓ : (∀ v, ι v),
      ∑ K' : {K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)) //
            0 < K'.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'.val =
      ∑ K' : NativePositionRetainedSubset (fun v => deg v (ℓ v)) (fun v => col v (ℓ v)),
        if 0 < K'.pairs then
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
            (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K'
        else 0 := fun ℓ =>
    (sum_ite_eq_sum_subtype (fun K' : NativePositionRetainedSubset (fun v => deg v (ℓ v))
      (fun v => col v (ℓ v)) => 0 < K'.pairs) (fun K' =>
        planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col v (ℓ v))
          (fun v => U v (ℓ v)) (fun v => dirs v (ℓ v)) α u root factor K')).symm
  have h := hasSum_branch_labels_pairs_flav_dep (r := 0) (m := m) B i z j deg col dirs U
    (fun p => 0 < p) hz hdeg2 hdeven K S hκ0 hρ hK hExact hKflav c hInv hsize α u huA hcons gc hzj
    hzn root factor hfactor hint hflav hsumP' g hg
  rw [hts]
  simpa only [hlhs] using h

end Self

section WickDep

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {ι : ∀ r : ℕ, Fin (r + 1) → Type*} (deg : ∀ r v, ι r v → ℕ)
  (col : ∀ r v ℓ, Fin (deg r v ℓ) → Bool × Bool)
  (dirs : ∀ r v ℓ, Fin (deg r v ℓ) → List (Fin 2))
  (U : ∀ r v ℓ, VectorMeasure ((Fin (deg r v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The contracted plane terms of a vertex-dependent tuple of order `r + 1`: the retained subsets
with a positive number of pairs (vertex-dependent version of `planeWickTerm`). -/
@[expose] noncomputable def planeWickTermDep (gc : ℂ) (c : ℕ → ℂ) {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1))
    (factor : ℂ) (ℓ : ∀ v, ι r v) : ℂ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg r v (ℓ v)) (fun v => col r v (ℓ v)) //
      0 < K.pairs},
    planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col r v (ℓ v))
      (fun v => U r v (ℓ v)) (fun v => dirs r v (ℓ v)) α u root factor K.val

/-- The norms of the contracted plane terms of a vertex-dependent tuple of order `r + 1`. -/
@[expose] noncomputable def planeWickNormDep (gc : ℂ) (c : ℕ → ℂ) {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1))
    (factor : ℂ) (ℓ : ∀ v, ι r v) : ℝ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg r v (ℓ v)) (fun v => col r v (ℓ v)) //
      0 < K.pairs},
    ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col r v (ℓ v))
      (fun v => U r v (ℓ v)) (fun v => dirs r v (ℓ v)) α u root factor K.val‖

/-- The value of the lattice side in order `r + 1`: the canonical self contraction of the single
kernel for `r = 0`, the canonical contractions of the data of `r + 1` vertices with the input
kernels `K (r + 1) v` for `r + 1 ≥ 2` vertices. -/
@[expose] noncomputable def wickFibreValue {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (K : ∀ r : ℕ, Fin (r + 1) → JetKernel p) {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ) : ℕ → ℂ
  | 0 => ∑' a : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf g a (K 0 0)).symbol (m + 1) α u
  | r + 1 => ∑' Dd : JetKernelOneStepColorDatum (r + 1 + 1),
      (JetKernel.oneStepColorContraction g (r + 1 + 1) Dd (K (r + 1))).symbol (m + 1) α u

/-- **The sum over the number of incoming blocks, vertex-dependent.**  The plane terms of the
contracted retained subsets, over the tuples of every order `r + 1` whose label family at the
vertex `v` is `ι r v`, with the weights `ω r`, form a summable family over the sigma type of the
tuples with sum `∑' r, ω r * wickFibreValue …` (vertex-dependent version of `hasSum_wick_labels`).
PROVEN UNDER FURTHER ASSUMPTIONS: the finite mass `hsumP`, `hsumR`, the integrability `hint`, the
flavour data `hflav`, `hKflav` and the hypotheses of `hasSum_branch_labels_self_flav_dep`,
`hasSum_branch_labels_branching_flav_dep`. -/
theorem hasSum_wick_labels_dep [∀ r v, Countable (ι r v)] (hz : ‖z j‖ < 1)
    [hU : ∀ r v ℓ, IsFiniteMeasure (U r v ℓ).variation]
    (hdeg2 : ∀ r v ℓ, 2 ≤ deg r v ℓ) (hdeven : ∀ r v ℓ, Even (deg r v ℓ))
    (K : ∀ r : ℕ, Fin (r + 1) → JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hK : ∀ r v, (K r v).FiniteAt κ ρ s')
    (hExact : ∀ r v, (K r v).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hKflav : ∀ r v, (K r v).ReferenceFlavorNeutral)
    (c : ℕ → ℂ)
    (hInv : ∀ r v, PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg r v) (col r v) (dirs r v)
      (U r v) j c (K r v))
    (hsize : ∀ r v, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg r v) (dirs r v) (U r v)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAtDep B i j (deg r) (col r) (dirs r) (U r) gc m
      (0 : Fin (r + 1)) 1)
    (hflav : ∀ r (ℓ : ∀ v, ι r v) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col r v (ℓ v)) ∨ U r v (ℓ v) = 0)
    (hsumP : ∀ r : ℕ, Summable (fun ℓ : (∀ v, ι r v) =>
      planeWickNormDep B i j deg col dirs U gc c α u (0 : Fin (r + 1)) 1 ℓ))
    (ω : ℕ → ℂ)
    (hsumR : Summable (fun x : (Σ r : ℕ, ∀ v, ι r v) =>
      ‖ω x.1‖ * planeWickNormDep B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun x : (Σ r : ℕ, ∀ v, ι r v) =>
        ω x.1 * planeWickTermDep B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2)
      (∑' r : ℕ, ω r * wickFibreValue g K α u r) := by
  let f : (Σ r : ℕ, ∀ v, ι r v) → ℂ := fun x =>
    ω x.1 * planeWickTermDep B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2
  have hfib : ∀ r : ℕ, HasSum (fun ℓ : (∀ v, ι r v) => f ⟨r, ℓ⟩)
      (ω r * wickFibreValue g K α u r) := by
    intro r
    cases r with
    | zero =>
      have h0 := hasSum_branch_labels_self_flav_dep B i z j (deg 0) (col 0) (dirs 0) (U 0) hz
        (hdeg2 0) (hdeven 0) (K 0) S hκ0 hρ (hK 0) (hExact 0) (hKflav 0) c (hInv 0) (hsize 0) α u
        huA hcons gc hzj hzn 0 1 one_ne_zero (hint 0) (hflav 0) (hsumP 0) g hg
      exact h0.mul_left (ω 0)
    | succ r' =>
      have h0 := hasSum_branch_labels_branching_flav_dep B i z j (deg (r' + 1)) (col (r' + 1))
        (dirs (r' + 1)) (U (r' + 1)) (Nat.le_add_left 1 r') hz (hdeg2 (r' + 1)) (hdeven (r' + 1))
        (K (r' + 1)) S hκ0 hρ (hK (r' + 1)) (hExact (r' + 1)) (hKflav (r' + 1)) c (hInv (r' + 1))
        (hsize (r' + 1)) α u huA hcons gc hzj hzn 0 1 one_ne_zero (hint (r' + 1))
        (hflav (r' + 1)) (hsumP (r' + 1)) g hg
      exact h0.mul_left (ω (r' + 1))
  have hf : Summable f := by
    refine Summable.of_norm_bounded hsumR fun x => ?_
    simp only [f, planeWickTermDep, planeWickNormDep, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  have hsig := hf.hasSum.sigma hfib
  rw [hsig.tsum_eq]
  exact hf.hasSum

end WickDep

end TiltedIsing.Impl.Reference.Packet7R1
