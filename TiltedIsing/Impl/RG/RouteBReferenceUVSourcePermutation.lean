-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactCarry
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry

/-! # Source permutation of the selected UV endpoint -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Permuting the commuting source labels transports only the source
coordinates of each UV coefficient. The fixed first-fermion pin is preserved. -/
theorem routeBReferenceOrders_sourcePermute_of_ViaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (r : ℕ) (π : Equiv.Perm (Fin m))
    (hV : ∀ (χ' : Fin m → Bool) (E : Set ((Fin f ⊕ Fin m) → ℝ × ℝ)),
      ViaUV D 0 (fun L hL M =>
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (packet7InitialRadius D / 2 * L) (packet7InitialRadius D / 2)
          hT (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 M r χ' α
          (.inl ⟨0, by omega⟩) E) (V f m hf χ' α r E)) :
    V f m hf (χ ∘ π) α r = (V f m hf χ α r).map
      (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π) := by
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ (Equiv.refl (Fin f)).sumCongr π
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  ext E hE
  rw [VectorMeasure.map_apply _ hR hE]
  refine tendsto_nhds_unique (hV (χ ∘ π) E).2 ((hV χ (R ⁻¹' E)).2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [dif_pos hL]
  apply congrArg (limUnder atTop)
  funext M
  let w := packet7InitialRadius D / 2
  let hw := packet7C3PositionScale_pos D
  let hT := mul_pos hw hL
  letI : Fact (0 < w * L) := ⟨hT⟩
  let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
  let F := nativeUVC3TopOrderedCoefficient (r := r) (f := f) (m := m)
    (w * L) hT (nativeUVTorusPotential (w * L) w hT hw) ⟨1, by norm_num⟩ 0 M
  have h := referenceUV_symmetrizeCoefficient_map_permute F χ α o (1 : Equiv.Perm (Fin f)) π
  have ho : (((1 : Equiv.Perm (Fin f)).sumCongr π).symm o) = o := rfl
  have hOne : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin f)) : ℤ) : ℂ) = 1 := by simp
  rw [ho, hOne, one_smul] at h
  simp only [Equiv.Perm.one_def, Equiv.coe_refl, Function.comp_id] at h
  change (referenceUV_symmetrizeCoefficient F χ α o) (R ⁻¹' E) =
    (referenceUV_symmetrizeCoefficient F (χ ∘ π) α o) E
  rw [h, VectorMeasure.map_apply _ hR hE]

/-- The same relabeling commutes with the absolutely convergent coupling series. -/
theorem routeBReferenceUVMeasure_sourcePermute_of_orders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (π : Equiv.Perm (Fin m)) (hfin hfin')
    (hV : ∀ r, V f m hf (χ ∘ π) α r = (V f m hf χ α r).map
      (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π)) :
    routeBReferenceUVMeasure D g V f m hf (χ ∘ π) α hfin' =
      (routeBReferenceUVMeasure D g V f m hf χ α hfin).map
        (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π) := by
  unfold routeBReferenceUVMeasure
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ (Equiv.refl (Fin f)).sumCongr π
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have h := referenceUV_sumCoefficients_smul_map _ _ hfin hfin' 1 R hR (fun r => by
    rw [hV, VectorMeasure.map_smul, one_smul])
  rw [one_smul] at h
  exact h

/-- The mixed sampling kernel is invariant under a common relabeling of
the continuum and lattice source coordinates. -/
theorem routeBReferenceMixedSample_sourcePermute
    (G : AdaptedInfraredCutoffData) (b : ℝ) (f m : ℕ) (hf : 2 ≤ f)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (π : Equiv.Perm (Fin m))
    (y : Fin (f+m-1+1) → Pt) :
    let S := nativeUVC3LatticeSlots f m hf
    let R := (Equiv.refl (Fin f)).sumCongr π
    let σ := (S.trans R).trans S.symm
    routeBReferenceMixedSample G f m hf b (W.map (fun x => x ∘ R)) (y ∘ σ) =
      routeBReferenceMixedSample G f m hf b W y := by
  intro S R σ
  let E := MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ.symm
  have hE (x : Fin (f+m-1+1) → ℝ × ℝ) : E x = x ∘ σ := by
    funext i
    simpa only [E, Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ × ℝ) x (σ i))
  have hSlots (i : Fin (f+m-1+1)) : S (σ i) = R (S i) := by simp [σ]
  have hRadius (i : Fin (f+m-1+1)) :
      routeBReferenceSlotRadius G f m hf b (σ i) = routeBReferenceSlotRadius G f m hf b i := by
    change (S (σ i)).elim _ _ = (S i).elim _ _
    rw [hSlots]
    cases h : S i <;> simp [h, R]
  let F := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x ∘ R
  let Q := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x ∘ S
  let U := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let H := fun x : Fin (f+m-1+1) → ℝ × ℝ => U ∘ x
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply _
  have hQ : Measurable Q := Measurable.of_eval fun i => measurable_pi_apply _
  have hH : Measurable H := Measurable.of_eval fun i => U.continuous.measurable.comp
    (measurable_pi_apply i)
  have hMap : (((W.map F).map Q).map H) = ((W.map Q).map H).map E := by
    ext A hA
    rw [VectorMeasure.map_apply _ hH hA,
      VectorMeasure.map_apply _ hQ (hH hA),
      VectorMeasure.map_apply _ hF (hQ (hH hA)),
      VectorMeasure.map_apply _ E.measurable hA,
      VectorMeasure.map_apply _ hH (E.measurable hA),
      VectorMeasure.map_apply _ hQ (hH (E.measurable hA))]
    congr 1
    ext x
    change H (Q (F x)) ∈ A ↔ E (H (Q x)) ∈ A
    rw [hE]
    have hx : H (Q (F x)) = H (Q x) ∘ σ := by
      funext i
      simp only [F, Q, H, Function.comp_apply, hSlots]
    rw [hx]
  change routeB_slotSample _ (((W.map F).map Q).map H) (y ∘ σ) =
    routeB_slotSample _ ((W.map Q).map H) y
  rw [hMap]
  unfold routeB_slotSample
  congr 1
  funext z
  rw [VectorMeasure.integral_map_equiv]
  congr 1
  funext x
  let k (i : Fin (f+m-1+1)) :=
    shellInverseFourierInterpolation (jetCircularSamplingCutoff (routeBReferenceSlotRadius G f m hf b i))
  calc
    (∏ i, k i (z + E x i - rgIntegerDisplacement ((y ∘ σ) i))) =
        ∏ i, k (σ i) (z + x (σ i) - rgIntegerDisplacement (y (σ i))) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [hE, Function.comp_apply, k, hRadius]
    _ = _ := Equiv.prod_comp σ (fun i => k i (z + x i - rgIntegerDisplacement (y i)))

/-- The initial source law inherits the source-coordinate symmetry of the
sampled UV coefficient family. The field projection retains its alternating sign. -/
theorem routeBReferencePhaseZeroSource_sourceSymmetry_of_measures
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hW : ∀ f m hf χ α (π : Equiv.Perm (Fin m)),
      W f m hf (χ ∘ π) α = (W f m hf χ α).map
        (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π)) :
    KernelChart.sourceSymmetry (routeBReferencePhaseZeroSource D b g c W) := by
  classical
  intro m e π
  let P (v : Fin (m+1) → CoefficientRgEdge) : PosWord :=
    (v 0, List.ofFn (v ∘ Fin.succ))
  have hOrd : routeBReferencePhaseZeroOrderedSource D b g c W (P (e ∘ π)) =
      routeBReferencePhaseZeroOrderedSource D b g c W (P e) := by
    funext f a x
    unfold routeBReferencePhaseZeroOrderedSource
    split_ifs with hf ha
    · let S := nativeUVC3LatticeSlots f (m+1) hf.1
      let R := (Equiv.refl (Fin f)).sumCongr π
      let σ := (S.trans R).trans S.symm
      let root : Fin f := ⟨0, by omega⟩
      let y (v : Fin (m+1) → CoefficientRgEdge) (i : Fin (f+(m+1)-1+1)) :=
        Sum.elim x (anchor ∘ v) (S i) - x root
      let weight (t : Bool) (l : Fin 3) :=
        c l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
          ((infraredScale D.shell 0 : ℂ) * Weak51.packet9InitialDensity D g (if t then 1 else -1))
      let α := packet7C3SeedLabelEquiv D f (fun i => referenceTorus_jetToLabel (a i).1)
      let Ix := Σ n : ℕ, Fin n → CoefficientRgEdge
      let index (l : List CoefficientRgEdge) : Ix := ⟨l.length, l.get⟩
      let row (l : Ix) :=
        let y' i := Sum.elim x (anchor ∘ l.2) (nativeUVC3LatticeSlots f l.1 hf.1 i) - x root
        ((f.factorial : ℂ) * (l.1.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ)) *
          (∑ χ : Fin l.1 → Bool, (∏ i, weight (χ i) (l.2 i).2) *
            routeBReferenceMixedSample D f l.1 hf.1 b (W f l.1 hf.1 χ α) y')
      have hi (v : Fin (m+1) → CoefficientRgEdge) : index ((P v).1 :: (P v).2) = ⟨m+1, v⟩ := by
        have he : (P v).1 :: (P v).2 = List.ofFn v := List.ofFn_succ.symm
        rw [he]
        exact Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn v i)
      change row (index ((P (e ∘ π)).1 :: (P (e ∘ π)).2)) =
        row (index ((P e).1 :: (P e).2))
      rw [hi, hi]
      let M := (f.factorial : ℂ) * ((m+1).factorial : ℂ) *
        (packet7C3SeedPhysicalFactor D f : ℂ)
      let F (v : Fin (m+1) → CoefficientRgEdge) (χ : Fin (m+1) → Bool) :=
        (∏ i, weight (χ i) (v i).2) *
          routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 χ α) (y v)
      change M * (∑ χ, F (e ∘ π) χ) = M * (∑ χ, F e χ)
      apply congrArg (M * ·)
      have hY : y (e ∘ π) = y e ∘ σ := by
        funext i
        have hSlots : S (σ i) = R (S i) := by simp [σ]
        simp only [y, Function.comp_apply, hSlots]
        cases h : S i <;> simp [R]
      let E : (Fin (m+1) → Bool) ≃ (Fin (m+1) → Bool) :=
        Equiv.piCongrLeft (fun _ => Bool) π
      apply Fintype.sum_equiv E (F (e ∘ π)) (F e)
      intro χ
      have hE : (E χ) ∘ π = χ := by
        funext i
        exact Equiv.piCongrLeft_apply_apply (fun _ => Bool) π χ i
      change (∏ i, weight (χ i) ((e ∘ π) i).2) *
        routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 χ α) (y (e ∘ π)) =
        (∏ i, weight ((E χ) i) (e i).2) *
          routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 (E χ) α) (y e)
      have hMeasure := (congrArg (fun x => W f (m+1) hf.1 x α) hE).symm.trans
        (hW f (m+1) hf.1 (E χ) α π)
      rw [hMeasure, hY, routeBReferenceMixedSample_sourcePermute]
      congr 1
      have hProd : (∏ i, weight (((E χ) ∘ π) i) ((e ∘ π) i).2) =
          ∏ i, weight ((E χ) i) (e i).2 :=
        Equiv.prod_comp π (fun i => weight ((E χ) i) (e i).2)
      rwa [hE] at hProd
    all_goals rfl
  funext f a x
  change (if (P (e ∘ π)).2.length ≤ 1 then (1 : ℂ)^((P (e ∘ π)).2.length+1) *
    jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource D b g c W (P (e ∘ π))) f a x else 0) =
    (if (P e).2.length ≤ 1 then (1 : ℂ)^((P e).2.length+1) *
    jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource D b g c W (P e)) f a x else 0)
  simp only [hOrd, P, List.length_ofFn, one_pow, one_mul]

end TiltedIsing.Impl.RG.Packet3
