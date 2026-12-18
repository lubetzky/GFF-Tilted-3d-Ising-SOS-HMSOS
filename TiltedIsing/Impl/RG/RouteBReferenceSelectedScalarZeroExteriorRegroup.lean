-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarDegreeCut
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import TiltedIsing.Impl.RG.RouteBReferenceScalarShapeFourier
import TiltedIsing.Impl.RG.RouteBReferenceFixedVacuumCut
import TiltedIsing.Impl.Reference.W4B1OrdinarySector
import TiltedIsing.Impl.Reference.PlaneLeafBound

/-! # The zero-exterior, two-source instance of contracted-sum regrouping -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The colour datum and its full leg labels at fixed positive even child degrees. -/
abbrev RouteBScalarCutLabels {n : ℕ} (d : Fin (n+1) → ℕ) :=
  Σ a : {a : SourceRGVacuumColorDatum (n+1) // a.degree = d},
    {legs : ∀ v, Fin (a.val.degree v + 2) → SelectedPlaneLeg //
      ∀ v k, (legs v k).1.2 = a.val.color v k}

/-- The actual scalar shape at a labelled cut, with the two source slots kept in order. -/
@[expose] noncomputable def routeBScalarCutShape {n : ℕ} {d : Fin (n+1) → ℕ}
    (owner : Fin 2 → Fin (n+1)) (a : RouteBScalarCutLabels d) : SelectedP180ScalarShape :=
  (packet9RouteBVacuumShapeFibreEquiv a.1.val owner a.2).val

/-- The signed row of an exchanged matching, including the shape normalization. -/
@[expose] noncomputable def routeBScalarCutRow
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (q : ReferenceSamplingPlane)
    (s : SelectedP180ScalarShape)
    (V : ∀ v, VectorMeasure ((Fin (s.fields v) ⊕ Fin (s.sources v)) → ℝ × ℝ) ℂ)
    (σ : Equiv.Perm (Fin s.q)) : ℂ :=
  let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
  let k : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
  let A := exchangedFamily (selectedPlaneOccurrenceFamily s)
  (selectedPlaneOccurrenceFactor s * A.wickSign) *
    planeRoutedReadoutTerm D g j A (exchangedPick s.pick) 0
      (selectedPlaneWhiteColour s) (selectedPlaneBlackColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots V k σ

/-- One local permutation tuple before division by the child field factorials.
Each permutation moves field labels and coordinates together and fixes source slots. -/
@[expose] noncomputable def routeBScalarCutPermutedRow
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (B : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : ReferenceSamplingPlane) (s : SelectedP180ScalarShape)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) : ℂ :=
  (∏ v, (π v).sign : ℂ) *
    routeBScalarCutRow D g j q s (fun v =>
      (B (s.fields v) (s.sources v)
        (fun l => (((s.legs v (π v l)).1.1, !(s.legs v (π v l)).1.2),
          (s.legs v (π v l)).2))
        (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).map
          (fun x => x ∘ Sum.map (π v).symm id)) σ

private theorem planeRoutedReadoutTerm_sum_fieldPermutations
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (s : SelectedP180ScalarShape) (q : ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (U : ∀ v, Equiv.Perm (Fin (s.fields v)) →
      VectorMeasure ((Fin (s.fields v) ⊕ Fin (s.sources v)) → ℝ × ℝ) ℂ)
    [∀ v π, IsFiniteMeasure (U v π).variation]
    (c : ∀ v, Equiv.Perm (Fin (s.fields v)) → ℂ) :
    routeBScalarCutRow D g j q s (fun v => ∑ π, c v π • U v π) σ =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)),
        (∏ v, c v (π v)) * routeBScalarCutRow D g j q s (fun v => U v (π v)) σ := by
  classical
  let A := exchangedFamily (selectedPlaneOccurrenceFamily s)
  let pick := exchangedPick s.pick
  let κ : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane :=
    Sum.elim Fin.elim0 ![(2 * Real.pi)⁻¹ • q, -((2 * Real.pi)⁻¹ • q)]
  let χ := selectedPlaneWhiteColour s
  let ψ := selectedPlaneBlackColour s
  let dirs v k := selectedPlaneDirections (s.legs v k)
  let P := packet7C3Parameters D
  let slot := s.sourceSlots
  let read (V : ∀ v, VectorMeasure ((Fin (s.fields v) ⊕ Fin (s.sources v)) → ℝ × ℝ) ℂ) :=
    planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs slot V κ σ
  have hRead :
      read (fun v => ∑ π, c v π • U v π) =
        ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) * read (fun v => U v (π v)) := by
    unfold read planeRoutedReadoutTerm
    split
    next hc =>
      split
      next hm =>
        let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
        let charge := retainedCharge (retainedVertex pick slot) κ
        let K := {e : Fin s.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
        let ν : Measure K := Measure.pi fun _ => volume
        let p (k : K) := G.routeMomenta charge k
        let μ k v := planeLegMomentum pick slot σ (p k) κ v
        let spec e := planeWickSpectrum D g j (χ (σ e))
          (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)
        let weight (k : K) := ∏ e, spec e (p k e)
        let leaf v π k := planeLeafReadout P (planeHalf_pos D) (U v π) (μ k v)
        let C : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (s.r+1) // v ≠ 0})
        let term (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (k : K) :=
          weight k * ∏ v, leaf v (π v) k
        have hMom (v : Fin (s.r+1)) : Continuous (fun k : K => μ k v) := by
          apply continuous_pi
          intro l
          rcases l with l | l
          · dsimp only [μ, planeLegMomentum]
            rcases hp : pick.symm ⟨v,l⟩ with b | (w | t)
            · simp only [Sum.elim_inl]
              exact continuous_routeMomenta G _ (σ.symm b)
            · simp only [Sum.elim_inr, Sum.elim_inl]
              exact (continuous_routeMomenta G _ w).neg
            · exact t.elim0
          · exact continuous_const
        have hWeight : Integrable weight ν := integrable_routed_prod G charge spec
          (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
          (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
          (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
        have hTerm (π : ∀ v, Equiv.Perm (Fin (s.fields v))) : Integrable (term π) ν := by
          have hLeaf : Continuous (fun k : K => ∏ v, leaf v (π v) k) :=
            continuous_finsetProd _ fun v _ =>
              (continuous_planeLeafReadout P _ (U v (π v))).comp (hMom v)
          apply hWeight.mul_bdd hLeaf.aestronglyMeasurable
            (c := ∏ v, (U v (π v)).variation.real Set.univ)
          exact Filter.Eventually.of_forall fun k => by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
              norm_planeLeafReadout_le P _ (U v (π v)) (μ k v)
        have hLeafSum (k : K) (v : Fin (s.r+1)) :
            planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) =
              ∑ π, c v π * leaf v π k := by
          let f := planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hF := measurable_planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hBound : ∀ x, ‖f x‖ ≤ 1 := fun x => (norm_planeLeafPhase P _ (μ k v) x).le
          unfold planeLeafReadout
          rw [VectorMeasure.integral_finsetSum_vectorMeasure]
          · exact Finset.sum_congr rfl fun π _ =>
              integral_complex_smul_vectorMeasure (U v π) (c v π) f hF hBound
          · intro π _
            let : IsFiniteMeasure ((c v π • U v π).variation) := by
              rw [VectorMeasure.variation_smul]
              infer_instance
            exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
              (Filter.Eventually.of_forall hBound)
        simp only [← mul_assoc (↑↑(Equiv.Perm.sign σ) : ℂ)
            ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
              Fintype.card {v : Fin (s.r+1) // v ≠ 0})]
        change (C * ∫ k, weight k *
          ∏ v, planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) ∂ν) =
          ∑ π, (∏ v, c v (π v)) * (C * ∫ k, term π k ∂ν)
        calc
          _ = C * ∫ k, ∑ π, (∏ v, c v (π v)) * term π k ∂ν := by
            congr 1
            apply integral_congr_ae
            filter_upwards with k
            simp_rw [hLeafSum k]
            rw [Fintype.prod_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun π _ => by
              rw [Finset.prod_mul_distrib]
              unfold term
              ring
          _ = _ := by
            rw [integral_finsetSum _ (fun π _ => (hTerm π).const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [integral_const_mul]
            ring
      next _ => simp
    next _ => simp
  change (_ * read _) = _
  rw [hRead, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => mul_left_comm _ _ _

/-- Expanding the alternating measure in a single scalar matching keeps the local
factorials outside the sum over independent permutations. -/
theorem routeB_scalarCutAlternatedRow_eq_sum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (R : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ReferenceSamplingPlane)
    (s : SelectedP180ScalarShape) (σ : Equiv.Perm (Fin s.q))
    (hFin : ∀ v β, IsFiniteMeasure
      (R (s.fields v) (s.sources v) β (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).variation) :
    routeBScalarCutRow D g j q s (selectedPlaneVertexInput s (routeBReceiverAlternated R) col) σ =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)),
        (∏ v, ((s.fields v).factorial : ℂ)⁻¹) * routeBScalarCutPermutedRow D g j R col q s π σ := by
  let U (v : Fin (s.r+1)) (π : Equiv.Perm (Fin (s.fields v))) :=
    (R (s.fields v) (s.sources v)
      (fun l => (((s.legs v (π l)).1.1, !(s.legs v (π l)).1.2), (s.legs v (π l)).2))
      (fun l => col (s.sourceSlots.symm ⟨v,l⟩))).map (fun x => x ∘ Sum.map π.symm id)
  let (v) (π) : IsFiniteMeasure (U v π).variation := by
    let := hFin v (fun l => (((s.legs v (π l)).1.1, !(s.legs v (π l)).1.2), (s.legs v (π l)).2))
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  change routeBScalarCutRow D g j q s
    (fun v => ∑ π, ((π.sign : ℂ) / ((s.fields v).factorial : ℂ)) • U v π) σ = _
  rw [planeRoutedReadoutTerm_sum_fieldPermutations D g j hz s q σ U]
  refine Finset.sum_congr rfl fun π _ => ?_
  change (∏ v, ((π v).sign : ℂ) / ((s.fields v).factorial : ℂ)) *
      routeBScalarCutRow D g j q s (fun v => U v (π v)) σ =
    (∏ v, ((s.fields v).factorial : ℂ)⁻¹) *
      ((∏ v, (π v).sign : ℂ) * routeBScalarCutRow D g j q s (fun v => U v (π v)) σ)
  rw [Finset.prod_div_distrib, div_eq_mul_inv, Finset.prod_inv_distrib]
  ring

/-- The finite scalar degree-owner sum read as a sum of signed matching rows. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_cutRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (R : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) :
    routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner =
      ∑ a : RouteBScalarCutLabels d, ∑ σ,
        routeBScalarCutRow D g j q (routeBScalarCutShape owner a)
          (selectedPlaneVertexInput (routeBScalarCutShape owner a) R col) σ := by
  unfold routeB_scalarDegreeOwnerExchangedSum
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [routeBScalarCutRow, routeBScalarCutShape, Finset.mul_sum, mul_assoc]
  rfl

/-- The cut has the fixed arity and uses two plus the incoming degree fields at each vertex. -/
theorem routeB_scalarCutShape_fields {n : ℕ} {d : Fin (n+1) → ℕ}
    (owner : Fin 2 → Fin (n+1)) (a : RouteBScalarCutLabels d) :
    (⟨(routeBScalarCutShape owner a).r, (routeBScalarCutShape owner a).fields⟩ :
      Σ r : ℕ, Fin (r+1) → ℕ) = ⟨n, fun v => d v+2⟩ := by
  unfold routeBScalarCutShape
  rw [vacuumShapeFibre_fixedCut a.1.val owner a.2]
  change (⟨n, fun v => a.1.val.degree v+2⟩ : Σ r : ℕ, Fin (r+1) → ℕ) = _
  rw [a.1.property]

/-- Local field permutations at the fixed child degrees, transported to the cut. -/
@[expose] noncomputable def routeBScalarCutFieldPermutations {n : ℕ} {d : Fin (n+1) → ℕ}
    (owner : Fin 2 → Fin (n+1)) (a : RouteBScalarCutLabels d)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) :
    ∀ v, Equiv.Perm (Fin ((routeBScalarCutShape owner a).fields v)) :=
  cast (congrArg (fun x : Σ r : ℕ, Fin (r+1) → ℕ =>
    ∀ v, Equiv.Perm (Fin (x.2 v))) (routeB_scalarCutShape_fields owner a).symm) π

private theorem scalarCutPermutations_sum_transport (b c : Σ r : ℕ, Fin (r+1) → ℕ) (h : b = c)
    (F : (∀ v, Equiv.Perm (Fin (b.2 v))) → ℂ) :
    (∑ π : ∀ v, Equiv.Perm (Fin (c.2 v)),
      (∏ v, ((c.2 v).factorial : ℂ)⁻¹) *
        F (cast (congrArg (fun x : Σ r : ℕ, Fin (r+1) → ℕ =>
          ∀ v, Equiv.Perm (Fin (x.2 v))) h.symm) π)) =
      ∑ π : ∀ v, Equiv.Perm (Fin (b.2 v)), (∏ v, ((b.2 v).factorial : ℂ)⁻¹) * F π := by
  subst c
  rfl

/-- Supply the scalar regrouping at the exact degrees and source owners of
the incoming assembly. The remaining receiver comparison is on projected
cuts at each fixed colour datum. -/
private theorem routeB_scalarDegreeOwnerExchangedSum_eq_of_alternatedCutComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (R B : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hRegroup : routeB_scalarDegreeOwnerExchangedSum D g j (routeBReceiverAlternated R) col q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner) :
    let T (W : SelectedPlaneWords) (a : RouteBScalarCutLabels d)
        (σ : Equiv.Perm (Fin (routeBScalarCutShape owner a).q)) :=
      routeBScalarCutRow D g j q (routeBScalarCutShape owner a)
        (selectedPlaneVertexInput (routeBScalarCutShape owner a) W col) σ
    (hConserved : ∀ a, (∑ l, ∑ σ, T (routeBReceiverAlternated R) ⟨a,l⟩ σ) =
      ∑ l, ∑ σ, T B ⟨a,l⟩ σ) →
    routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j B col q d owner := by
  intro T hConserved
  rw [← hRegroup, routeB_scalarDegreeOwnerExchangedSum_eq_cutRows, routeB_scalarDegreeOwnerExchangedSum_eq_cutRows]
  change (∑ a, ∑ σ, T (routeBReceiverAlternated R) a σ) = ∑ a, ∑ σ, T B a σ
  simp_rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => hConserved a

/-- Zero exterior fields and two ordered sources in the contracted-sum
regrouping. The cut labels carry the full field word. The only local inputs
are the signed matching transport and the comparison of the projected
receivers at each fixed colour datum. -/
theorem routeB_scalarDegreeOwnerExchangedSum_eq_of_contractedRegroup
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (R B : SelectedPlaneWords)
    (col : Fin 2 → Fin 3) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hRegroup : ∀ (v : Type) [Fintype v] [DecidableEq v] (fields : v → ℕ)
      (leftPick : (∀ i, Equiv.Perm (Fin (fields i))) → Type) (rightPick : Type)
      (leftMatch : ∀ π, leftPick π → Type) (rightMatch : rightPick → Type)
      [∀ π, Fintype (leftPick π)] [Fintype rightPick]
      [∀ π p, Fintype (leftMatch π p)] [∀ p, Fintype (rightMatch p)]
      (pick : ∀ π, leftPick π ≃ rightPick)
      (matching : ∀ π p, leftMatch π p ≃ rightMatch (pick π p))
      (left : ∀ π p, leftMatch π p → ℂ) (right : ∀ p, rightMatch p → ℂ),
      (∀ π p σ, left π p σ = right (pick π p) (matching π p σ)) →
        (∑ π, (∏ i, ((fields i).factorial : ℂ)⁻¹) * ∑ p, ∑ σ, left π p σ) =
          ∑ p, ∑ σ, right p σ) :
    let P := RouteBScalarCutLabels d
    let M (a : P) := Equiv.Perm (Fin (routeBScalarCutShape owner a).q)
    let F := ∀ v, Equiv.Perm (Fin (d v+2))
    let L (π : F) (a : P) (σ : M a) :=
      routeBScalarCutPermutedRow D g j R col q (routeBScalarCutShape owner a)
        (routeBScalarCutFieldPermutations owner a π) σ
    let T (W : SelectedPlaneWords) (a : P) (σ : M a) :=
      routeBScalarCutRow D g j q (routeBScalarCutShape owner a)
        (selectedPlaneVertexInput (routeBScalarCutShape owner a) W col) σ
    ∀ (pick : F → P ≃ P) (matching : ∀ π a, M a ≃ M (pick π a)),
      (hRow : ∀ π a σ, L π a σ = T R (pick π a) (matching π a σ)) →
      (hConserved : ∀ a, (∑ l, ∑ σ, T (routeBReceiverAlternated R) ⟨a,l⟩ σ) =
        ∑ l, ∑ σ, T B ⟨a,l⟩ σ) →
      routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner =
        routeB_scalarDegreeOwnerExchangedSum D g j B col q d owner := by
  intro P M F L T pick matching hRow hConserved
  apply routeB_scalarDegreeOwnerExchangedSum_eq_of_alternatedCutComparison D g j R B col q d owner
  · rw [routeB_scalarDegreeOwnerExchangedSum_eq_cutRows, routeB_scalarDegreeOwnerExchangedSum_eq_cutRows]
    change (∑ a, ∑ σ, T (routeBReceiverAlternated R) a σ) = ∑ a, ∑ σ, T R a σ
    let w : ℂ := ∏ v, (((d v+2).factorial : ℂ)⁻¹)
    have hExpand (a : P) (σ : M a) : T (routeBReceiverAlternated R) a σ = ∑ π, w * L π a σ := by
      have h := routeB_scalarCutAlternatedRow_eq_sum D g j hz R col q (routeBScalarCutShape owner a) σ
        (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
      refine h.trans ?_
      exact (scalarCutPermutations_sum_transport _ _ (routeB_scalarCutShape_fields owner a)
        (fun π => routeBScalarCutPermutedRow D g j R col q (routeBScalarCutShape owner a) π σ)).symm
    refine Eq.trans ?_ (hRegroup (Fin (n+1)) (fun v => d v+2) (fun _ => P) P
      (fun _ => M) M pick matching L (T R) hRow)
    calc
      _ = ∑ a, ∑ σ, ∑ π, w * L π a σ :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => hExpand a σ
      _ = ∑ a, ∑ π, ∑ σ, w * L π a σ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ π, ∑ a, ∑ σ, w * L π a σ := Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum, w]
        refine Finset.sum_congr (by ext; simp) fun π _ => ?_
        refine Finset.sum_congr (by ext; simp) fun a _ => ?_
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · exact hConserved

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
