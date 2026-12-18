-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowWrappedDilation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Dilation of ordered ordinary finite-window coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

private theorem orderedOrdinary_selected_density {f : ℕ} (w : Window) (r : ℕ)
    (i : {i // i ∈ referenceUV_bareSelections r 0 f}) (a : Slots f 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      (Fin.elim0 : Fin 0 → Bool) i a
    let A' := referenceUV_bareSelectedCoefficient T
      (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) (Fin.elim0 : Fin 0 → Bool) i a
    let G x := (monomialBasis A'.probeSize).coord A'.monomial
      (gaussianCovarianceJointCumulant
        (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
          A'.blackChirality A'.whiteChirality (A'.blackPosition x) (A'.whitePosition x))
        (A'.occurrences.insertion (gaussianPhysicalSourceVectors id id (A'.retainedProbes x))))
    let F := nativeWindowSelectionDensity w r (Fin.elim0 : Fin 0 → Bool) i a
    F = fun x => (c ^ ((4*r-f)/2) : ℝ) • G (s • x) := by
  intro s T hs c A A' G F
  let G₀ x := (monomialBasis A.probeSize).coord A.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
        A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x))
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))
  have hA : A' = { A with measure := A'.measure } := rfl
  have hG : G = G₀ := by
    dsimp only [G, G₀]
    rw [hA]
  rw [hG]
  funext x
  have hdensity := finiteWindow_selectionDensity_eq_dilatedCumulant w Fin.elim0 i a x
    k top M hM hN hk htop
  have hPairs : A.contractedPairs = (4*r-f)/2 := by
    simpa only [Nat.mul_zero, Nat.add_zero] using
      referenceUV_bareSelected_contractedPairs w.L (referenceUV_gaussianTorusPotential w.L)
        (Fin.elim0 : Fin 0 → Bool) i a
  have hscale : (-((s : ℂ) / ((packet7C3Parameters w.D).sqrtDisc : ℂ))) ^
      A.contractedPairs = ((c ^ ((4*r-f)/2) : ℝ) : ℂ) := by
    rw [hPairs]
    simp only [c, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_div]
  exact hdensity.trans (congrArg (fun d : ℂ => d * G₀ (s • x)) hscale)

/-- A signed ordinary selection of the finite-window logarithm. -/
private noncomputable def finiteWindow_orderedOrdinarySelection {f : ℕ} (w : Window) (r : ℕ) (a : Slots f 0)
    (i : {i // i ∈ referenceUV_bareSelections r 0 f}) : VM f 0 :=
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
    (Fin.elim0 : Fin 0 → Bool) i a
  (A.measure.withDensity (nativeWindowSelectionDensity w r Fin.elim0 i a)
    (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor a ∘ A.positions)

/-- A signed ordinary selection of the canonical band cumulant. -/
private noncomputable def finiteWindow_topOrdinarySelection {f : ℕ} (T : ℝ) (hT : 0 < T)
    (v : ReferenceUVSquareTorus T → ℂ) (top : NativeUVC3TopDilation) (M r : ℕ)
    (a : Slots f 0) (i : {i // i ∈ referenceUV_bareSelections r 0 f}) : VM f 0 :=
  let A := referenceUV_bareSelectedCoefficient T v (Fin.elim0 : Fin 0 → Bool) i a
  let G x := (monomialBasis A.probeSize).coord A.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T hT top 0 M
        A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x))
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))
  (A.measure.withDensity G (ContinuousLinearMap.mul ℝ ℂ)).map
    (referenceUV_reanchor a ∘ A.positions)

/-- The pinned ordinary selection in the dilated window retains its signed covariance factor. -/
private theorem finiteWindow_orderedOrdinarySelection_map_smul {f : ℕ} (w : Window) (r : ℕ)
    (i : {i // i ∈ referenceUV_bareSelections r 0 f}) (a : Slots f 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hT : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (finiteWindow_orderedOrdinarySelection w r a i).map (fun x => s • x) =
      (c ^ ((4*r-f)/2) * J) •
        finiteWindow_topOrdinarySelection T (mul_pos hs w.pos)
          (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) top M r a i := by
  classical
  intro s T hs c J
  let A := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
    (Fin.elim0 : Fin 0 → Bool) i a
  let A' := referenceUV_bareSelectedCoefficient T
    (nativeUVTorusPotential T s (mul_pos hs w.pos) hs) (Fin.elim0 : Fin 0 → Bool) i a
  let G x := (monomialBasis A'.probeSize).coord A'.monomial
    (gaussianCovarianceJointCumulant
      (nativeUVC3TopOccurrenceCovariance T (mul_pos hs w.pos) top 0 M
        A'.blackChirality A'.whiteChirality (A'.blackPosition x) (A'.whitePosition x))
      (A'.occurrences.insertion (gaussianPhysicalSourceVectors id id (A'.retainedProbes x))))
  let O := referenceUV_reanchor a ∘ A'.positions
  let F := nativeWindowSelectionDensity w r (Fin.elim0 : Fin 0 → Bool) i a
  let B := ContinuousLinearMap.mul ℝ ℂ
  change ((A.measure.withDensity F B).map O).map (fun x => s • x) =
    (c ^ ((4*r-f)/2) * J) • (A'.measure.withDensity G B).map O
  let e : ReferenceUVBarePositions r 0 ≃ᵐ ReferenceUVBarePositions r 0 :=
    MeasurableEquiv.smul₀ s hs.ne'
  have hμ : A.measure.map e = J • A'.measure := by
    change (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L)
      (referenceUV_bareOutputSite i a)).map e =
        J • referenceUV_barePinnedMeasure T (nativeUVTorusPotential T s (mul_pos hs w.pos) hs)
          (referenceUV_bareOutputSite i a)
    exact finiteWindow_barePinnedMeasure_map_smul w.L s hL hs hT
      (referenceUV_bareOutputSite i a)
  have hd : F = fun x => (c ^ ((4*r-f)/2) : ℝ) • G (e x) :=
    orderedOrdinary_selected_density w r i a k top M hM hN hk htop
  have hm : Measurable (O) := (referenceUV_reanchor_measurable a).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have ho : (fun x => s • O x) = O ∘ e := by
    funext x b
    change s • (x (referenceUV_bareOutputSite i b) - x (referenceUV_bareOutputSite i a)) =
      s • x (referenceUV_bareOutputSite i b) - s • x (referenceUV_bareOutputSite i a)
    exact smul_sub _ _ _
  exact transport_row A.measure A'.measure e O hm (fun x => s • x)
    (measurable_const_smul _) ho F G _ J hμ hd

private abbrev OrdinarySelection (r f : ℕ) := {i // i ∈ referenceUV_bareSelections r 0 f}

private noncomputable def ordinarySelectedWords {f : ℕ} (r : ℕ) (β : Fin f → Bool × Bool) :
    Finset (OrdinarySelection r f) :=
  Finset.univ.filter (fun i => referenceUV_bareRetainedWord Fin.elim0 i = β)

private theorem ordinaryOrdered_eq_sum {f : ℕ} (w : Window) (r : ℕ) (β : Fin f → Bool × Bool)
    (a : Slots f 0) :
    ordered w r Fin.elim0 β a =
      ((r.factorial : ℂ)⁻¹) • ∑ i ∈ ordinarySelectedWords r β, finiteWindow_orderedOrdinarySelection w r a i := by
  unfold ordered
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_div]
  rfl

private theorem topOrdinaryOrdered_eq_sum {f : ℕ} (T : ℝ) (hT : 0 < T)
    (v : ReferenceUVSquareTorus T → ℂ) (top : NativeUVC3TopDilation) (M r : ℕ)
    (β : Fin f → Bool × Bool) (a : Slots f 0) :
    nativeUVC3TopOrderedCoefficient (r := r) T hT v top 0 M Fin.elim0 β a =
      ((r.factorial : ℂ)⁻¹) • ∑ i ∈ ordinarySelectedWords r β, finiteWindow_topOrdinarySelection T hT v top M r a i := by
  unfold nativeUVC3TopOrderedCoefficient
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  rfl

private theorem map_ordinaryWeighted_sum {ι : Type*} {f : ℕ} (S : Finset ι) (X Y : ι → VM f 0)
    (e : Pos f 0 → Pos f 0) (c : ℂ) (d : ℝ)
    (h : ∀ i ∈ S, (X i).map e = d • Y i) :
    (c • ∑ i ∈ S, X i).map e = d • c • ∑ i ∈ S, Y i := by
  rw [VectorMeasure.map_smul, vmap_sum]
  have hSum := Finset.sum_congr rfl h
  rw [hSum, ← Finset.smul_sum, smul_comm c d]

/-- The scale change of the actual ordered zero-source coefficient.
The explicit scalar keeps the Haar, potential, and signed covariance powers. -/
theorem finiteWindow_orderedOrdinary_map_smul {f : ℕ} (w : Window) (r : ℕ)
    (β : Fin f → Bool × Bool) (a : Slots f 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hT : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (ordered w r Fin.elim0 β a).map (fun x => s • x) =
      (c ^ ((4*r-f)/2) * J) • nativeUVC3TopOrderedCoefficient (r := r) T
        (mul_pos hs w.pos) (nativeUVTorusPotential T s (mul_pos hs w.pos) hs)
        top 0 M Fin.elim0 β a := by
  intro s T hs c J
  let v := nativeUVTorusPotential T s (mul_pos hs w.pos) hs
  let d : ℝ := c ^ ((4*r-f)/2) * J
  have hrow (i : OrdinarySelection r f) :
      (finiteWindow_orderedOrdinarySelection w r a i).map (fun x => s • x) =
        d • finiteWindow_topOrdinarySelection T (mul_pos hs w.pos) v top M r a i :=
    finiteWindow_orderedOrdinarySelection_map_smul w r i a k top M hM hL hT hN hk htop
  rw [ordinaryOrdered_eq_sum, topOrdinaryOrdered_eq_sum]
  exact map_ordinaryWeighted_sum (ordinarySelectedWords r β) (finiteWindow_orderedOrdinarySelection w r a)
    (finiteWindow_topOrdinarySelection T (mul_pos hs w.pos) v top M r a) (fun x => s • x)
    ((r.factorial : ℂ)⁻¹) d (fun i _ => hrow i)

/-- In canonical units the signed, projected ordinary window coefficient
is the corresponding canonical pinned coefficient with its explicit scalar. -/
theorem finiteWindow_ordinaryTorus_map_smul {f : ℕ} (w : Window) (r : ℕ) (hr : 0 < r) (hf : Even f)
    (β : Fin f → Bool × Bool) (a : Slots f 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hSide : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    letI : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (lift w r Fin.elim0 β a).torus.map (fun x => s • x) =
      (c ^ ((4*r-f)/2) * J) • nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs
        top 0 M r Fin.elim0 β a := by
  classical
  intro s T hs c J
  let hT : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let : Nonempty (Fin (r+0)) := ⟨⟨0, hr⟩⟩
  let v := nativeUVTorusPotential T s (mul_pos hs w.pos) hs
  let d : ℝ := c ^ ((4*r-f)/2) * J
  let W (η : Fin 0 → Bool) (γ : Fin f → Bool × Bool) (b : Slots f 0) :=
    referenceUV_wrappedCoefficientReanchor w.L b (ordered w r η γ b)
  let K := nativeUVC3TopOrderedCoefficient (r := r) (f := f) (m := 0) T (mul_pos hs w.pos) v top 0 M
  let W' (η : Fin 0 → Bool) (γ : Fin f → Bool × Bool) (b : Slots f 0) :=
    referenceUV_wrappedCoefficientReanchor T b (K η γ b)
  let e (x : Pos f 0) := s • x
  have he : Measurable e := measurable_const_smul _
  have hW (η : Fin 0 → Bool) (γ : Fin f → Bool × Bool) (b : Slots f 0) :
      (W η γ b).map e = d • W' η γ b := by
    have hη : η = Fin.elim0 := Subsingleton.elim _ _
    subst η
    unfold W W'
    rw [finiteWindow_wrappedCoefficient_map_smul w.L s hs,
      finiteWindow_orderedOrdinary_map_smul w r γ b k top M hM hL hSide hN hk htop,
      vreal_smul_eq, referenceUV_wrappedCoefficientReanchor_smul, ← vreal_smul_eq]
  have hSym :
      (referenceUV_symmetrizeCoefficient W Fin.elim0 β a).map e =
        d • referenceUV_symmetrizeCoefficient W' Fin.elim0 β a := by
    unfold referenceUV_symmetrizeCoefficient
    simp only [VectorMeasure.map_smul, vmap_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    have hp : Measurable (fun x : Pos f 0 => x ∘ p.sumCongr t) :=
      Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
    rw [vmap_map _ hp he,
      show e ∘ (fun x : Pos f 0 => x ∘ p.sumCongr t) =
        (fun x : Pos f 0 => x ∘ p.sumCongr t) ∘ e from rfl,
      ← vmap_map _ he hp, hW, VectorMeasure.map_smul]
    simp only [smul_comm d]
  obtain ⟨A, B, D, _, _, _, hv⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hvc : Continuous v := (hv T hT.out hSide).continuous
  have hwrap :
      referenceUV_symmetrizeCoefficient W' Fin.elim0 β a =
        referenceUV_wrappedCoefficientReanchor T a
          (nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs top 0 M r Fin.elim0 β a) := by
    unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
    simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [W', K, v, Nat.cast_zero, VectorMeasure.map_smul,
      referenceUV_wrappedMeasure_map_permutations]
  change (referenceUV_symmetrizeCoefficient W Fin.elim0 β a).map e = _
  rw [hSym, hwrap, ← nativeUVC3TopCoefficient_wrapReanchor T s _ hs top 0 M hvc
    hf Fin.elim0 β a a]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
