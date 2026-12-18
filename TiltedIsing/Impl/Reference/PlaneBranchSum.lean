-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchTerm
public import TiltedIsing.Impl.Reference.PlaneScalars
import Mathlib.Tactic

/-! # The sum over the lattice data and the label tuples of one branching order

Step (b4-datum, R3), piece 10.  For a fixed number `r + 1` of input vertices, the plane term
`planeTerm` of a tuple of plane blocks and a retained subset `K` is the output term of the plane
rows of `K`, times the product of the degree factors, divided by the constants of the plane
identity.  The sum over the lattice data of the norms of the lattice terms of a tuple of blocks is
the sum over the retained subsets of the norms of the plane terms
(`hasSum_datumTerm_norm_gen`); consequently the plane-side norm summability over the tuples gives
the joint summability of the lattice terms over the data and the tuples, and the sum over the label
tuples of the plane terms is the sum over the data of the symbols of the canonical contractions
(`hasSum_branch_labels`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The plane term of a retained subset `K` of a tuple of plane blocks: the product of the degree
factors times the output term of the plane rows of `K`, divided by the constants of the plane
identity `planeRows_readout_eq_latticeDatum`; it vanishes unless the retained degree is `m + 2`. -/
@[expose] noncomputable def planeTerm (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ}
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) : ℂ :=
  if hdeg : K.degree = m + 2 then
    (∏ v, cc (fb v)) * planeOutputTerm D K.colors
      (planeHistoryRowSum D g j K.occurrences K.pick root
        (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
        (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
        (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
      (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
    (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
      ((((packet7C3Parameters D).sqrtDisc : ℂ) /
        ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
  else 0

section Seed

variable {r : ℕ} {fb : Fin (r + 1) → ℕ} {colb : ∀ v, Fin (fb v) → Bool × Bool}

/-- The number of slots of a retained subset: the retained degree plus twice the number of pairs. -/
theorem sum_fb_eq (K : NativePositionRetainedSubset fb colb) :
    ∑ v, fb v = K.degree + 2 * K.pairs := by
  have h := Fintype.card_congr K.pick
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at h
  omega

/-- With the degree factors the physical seed factors, the plane term is the physical seed factor
of the retained degree times the output term of the plane rows, divided by `factor`. -/
theorem planeTerm_seed (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2) :
    planeTerm D g j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) colb Ub dirb α u root factor
        K =
      (packet7C3SeedPhysicalFactor D K.degree : ℂ) * planeOutputTerm D K.colors
        (planeHistoryRowSum D g j K.occurrences K.pick root
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
          (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
        (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
        factor := by
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hC : ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
        K.pairs) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (div_ne_zero ?_ ?_))
    · exact_mod_cast (pow_pos hs 2).ne'
    · exact_mod_cast hsq
    · exact_mod_cast hs.ne'
  unfold planeTerm
  rw [dif_pos hdeg, prod_packet7C3SeedPhysicalFactor_complex D fb K.degree K.pairs (sum_fb_eq K)]
  generalize ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
    ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
      K.pairs))) = C at hC ⊢
  rw [mul_assoc, mul_comm C, ← mul_assoc, mul_div_mul_right _ _ hC]

end Seed

section Norm

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} (cc : ℕ → ℂ) {m : ℕ}
  (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

/-- The sum over the lattice data of the norms of the lattice terms of a tuple of plane blocks is
the sum over the retained subsets of the norms of the plane terms. -/
theorem hasSum_datumTerm_norm_gen
    (g : ℂ) (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {fb : Fin (r + 1) → ℕ} (hfb : ∀ v, 2 ≤ fb v) (hfe : ∀ v, Even (fb v))
    (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (Ub v).variation] (dirb : ∀ v, Fin (fb v) → List (Fin 2))
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ K : NativePositionRetainedSubset fb colb, K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks fb (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb H.1.val
          H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (colb v))
    (hκ : ∀ (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
          ‖datumTerm D z j cc colb Ub dirb α u Dd πin‖)
      (∑ K : NativePositionRetainedSubset fb colb,
        ‖planeTerm D g j cc colb Ub dirb α u root factor K‖) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1) → ℕ, ∀ v, fb v = d v + 2 :=
    ⟨fun v => fb v - 2, fun v => by have := hfb v; show fb v = fb v - 2 + 2; omega⟩
  obtain rfl : fb = fun v => d v + 2 := funext hd
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hCne : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) colb,
      ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
          K.pairs) ≠ 0 := by
    intro K
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (div_ne_zero ?_ ?_))
    · exact_mod_cast (pow_pos hs 2).ne'
    · exact_mod_cast hsq
    · exact_mod_cast hs.ne'
  have hP : (∏ v, ((d v + 2).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let κ : NativePositionRetainedSubset (fun v => d v + 2) colb → ℝ := fun K =>
    ‖planeTerm D g j cc colb Ub dirb α u root factor K‖ / ‖∏ v, ((d v + 2).factorial : ℂ)‖
  have hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) colb)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      ‖datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm)‖ =
        κ K := by
    intro K π'
    by_cases hdeg : K.degree = m + 2
    · have hk := datumTerm_planeLatticeDatum D z j cc colb Ub dirb α u g hzj hz K π' hfe
        (.inl ⟨0, K.degree_pos⟩) factor root (hint K hdeg) hflav hdeg (hκ K hdeg) hcons
      have hk2 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
          (fun v => (π' v).symm) * ∏ v, ((d v + 2).factorial : ℂ) =
          planeTerm D g j cc colb Ub dirb α u root factor K := by
        unfold planeTerm
        rw [dif_pos hdeg, eq_div_iff (mul_ne_zero hfactor (hCne K))]
        linear_combination hk
      simp only [κ]
      rw [← hk2, norm_mul]
      field_simp
    · have h0 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
          (fun v => (π' v).symm) = 0 := by
        unfold datumTerm
        rw [dite_eq_right]
        rw [planeLatticeDatum_external]
        exact hdeg
      have h1 : planeTerm D g j cc colb Ub dirb α u root factor K = 0 := by
        unfold planeTerm
        rw [dif_neg hdeg]
      simp only [κ, h0, h1, norm_zero, zero_div]
  have hrange : ∀ x : (Σ Dd : JetKernelOneStepColorDatum (r + 1),
      ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
      x ∉ Set.range (planeFibreMap colb hfe) →
      ‖datumTerm D z j cc colb Ub dirb α u x.1 x.2‖ = 0 := fun x hx => by
    rw [datumTerm_eq_zero_of_not_range D z j cc colb Ub dirb α u hfe x hx, norm_zero]
  have h := hasSum_planeFibre colb hfe
    (fun x => ‖datumTerm D z j cc colb Ub dirb α u x.1 x.2‖) hrange κ hind
  convert h using 1
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [κ, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hP' : ‖∏ v, ((d v + 2).factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  have hPeq : (∏ v, ((d v + 2).factorial : ℝ)) = ‖∏ v, ((d v + 2).factorial : ℂ)‖ := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp
  push_cast
  rw [hPeq]
  field_simp

end Norm

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The pre-trim identity of one branching order: for input vertices `r + 1` and the output labels
`(α, u)` of degree `m + 2`, the sum over the tuples of input labels of the plane terms of their
retained subsets is the sum over the selection data of the symbols of the canonical contractions.
PROVEN UNDER FURTHER ASSUMPTIONS: the finite mass `hsumP` of the plane terms, the integrability
`hint` of the placed history densities, the flavour neutrality `hflav` of the input blocks and
`hneut` of the output word. -/
theorem hasSum_branch_labels (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {r m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (hneut : ∑ k, referenceFlavorCharge (α k) = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (r + 1) → I) v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)))
    (hsumP : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) := by
  let F : JetKernelOneStepColorDatum (r + 1) → (Fin (r + 1) → I) → ℂ := fun Dd ℓ =>
    ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
      datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
        (fun v => dirs (ℓ v)) α u Dd πin
  have hi : ∀ Dd : JetKernelOneStepColorDatum (r + 1), HasSum (F Dd)
      ((JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) :=
    fun Dd => oneStepColorContraction_symbol_hasSum_datumTerm B i z j deg col dirs U hz Dd V S hκ0
      hρ hV hExact c hInv hsize α u huA hcons g hg
  have hκ : ∀ (ℓ : Fin (r + 1) → I)
      (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)))
      (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) k
        = 0 := by
    intro ℓ K hdeg
    refine planeRetained_sum_eq_zero_of_neutral (packet7C3SelectedChart B i) _ _ ?_ ?_
    · rw [← hcons]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
    · rw [← hneut]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
  have hii : ∀ ℓ : Fin (r + 1) → I, HasSum (fun Dd => F Dd ℓ)
      (∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K) := fun ℓ =>
    hasSum_datumTerm_planeOutput_gen (packet7C3SelectedChart B i) z j c α u gc hzj hzn
      (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
      (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ) (hflav ℓ) (hκ ℓ) hcons
  have hnorm : ∀ ℓ : Fin (r + 1) → I,
      HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
          ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u Dd πin‖)
      (∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K‖) := fun ℓ =>
    hasSum_datumTerm_norm_gen (packet7C3SelectedChart B i) z j c α u gc hzj hzn
      (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
      (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ) (hflav ℓ) (hκ ℓ) hcons
  let G : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) → ℝ := fun p =>
    ∑ πin : (∀ v, Equiv.Perm (Fin (p.2.degree v + 2))),
      ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (p.1 v)) (fun v => U (p.1 v))
        (fun v => dirs (p.1 v)) α u p.2 πin‖
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun p => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine ⟨fun ℓ => (hnorm ℓ).summable, ?_⟩
    have : (fun ℓ : Fin (r + 1) → I => ∑' Dd : JetKernelOneStepColorDatum (r + 1), G (ℓ, Dd)) =
        fun ℓ => ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
            (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖ :=
      funext fun ℓ => (hnorm ℓ).tsum_eq
    rw [this]
    exact hsumP
  have hF : Summable (fun p : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) =>
      F p.2 p.1) := by
    refine Summable.of_norm_bounded hG fun p => ?_
    exact norm_sum_le _ _
  have h1 := hF.hasSum.prod_fiberwise hii
  have h2 : HasSum (fun q : JetKernelOneStepColorDatum (r + 1) × (Fin (r + 1) → I) => F q.1 q.2)
      (∑' p : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1), F p.2 p.1) :=
    (Equiv.hasSum_iff (f := fun q : JetKernelOneStepColorDatum (r + 1) × (Fin (r + 1) → I) =>
      F q.1 q.2) (Equiv.prodComm (Fin (r + 1) → I) (JetKernelOneStepColorDatum (r + 1)))).mp
      hF.hasSum
  have h3 := h2.prod_fiberwise hi
  rw [h3.tsum_eq]
  exact h1

end Labels

end TiltedIsing.Impl.Reference.Packet7R1
