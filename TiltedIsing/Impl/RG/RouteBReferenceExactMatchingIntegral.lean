-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSourcedImageSum
public import TiltedIsing.Impl.RG.RouteBReferenceSourcedWickIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceSourcedVertexSymbols
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import TiltedIsing.Impl.Reference.LabelTupleInterchange
import Mathlib.Tactic.LinearCombination

/-! # The exact routed integral of a signed sourced matching -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG

/-- Every incoming symbol in the routed matching uses its own field
word and the displacements of all the source slots assigned to it. -/
@[expose] noncomputable def routeBMatchingIncomingSymbol
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (X : Fin r → Type*) (K : ∀ v, X v → ℂ)
    (pos : ∀ v, X v → Fin (A.words v).length → ℤ × ℤ)
    (jet : ∀ v, X v → Fin (A.words v).length → JetMultiIndex)
    (owner : Fin m → Fin r) (η : Fin m → ℝ × ℝ)
    (offset : (l : Fin m) → X (owner l) → Fin 2 → ℤ)
    (t : Fin q → ℝ × ℝ) (v : Fin r) : ℂ :=
  let β := routedSlotLabels σ w α ∘ (A.words v).get
  let p := routedSlotMomenta σ t u ∘ (A.words v).get
  ∑' y : X v, K v y * (jetSymbolPhase β p (pos v y) * jetWordMultiplier β (jet v y) p) *
    ∏ l : {l // owner l = v}, Complex.exp
      (referenceLatticeFourierPairing (referenceWickCenterMomentum (η l)) (offset l (l.property.symm ▸ y)))

/-- The lattice sum of a signed matching with ordered source phases
has the exact loop integral of its incoming symbols. Nonzero reciprocal
total momentum gives zero when all incoming words have exact support. -/
theorem routeB_sourcedMatching_eq_exactIntegral_of_incomingSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (root : Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (X : Fin r → Type*) [∀ v, Countable (X v)] (K : ∀ v, X v → ℂ)
    (hK : ∀ v, Summable (fun y => ‖K v y‖))
    (pos : ∀ v, X v → Fin (A.words v).length → ℤ × ℤ)
    (jet : ∀ v, X v → Fin (A.words v).length → JetMultiIndex)
    (owner : Fin m → Fin r) (η : Fin m → ℝ × ℝ)
    (offset : (l : Fin m) → X (owner l) → Fin 2 → ℤ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ D.shell.p w α u
    let src := referenceWickCenterMomentum ∘ η
    let F := routeBMatchingIncomingSymbol A σ w α u X K pos jet owner η offset
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    let charge t v := (∑ l, infraredPhysicalMomenta D.shell.p
      (routedSlotLabels σ w α ∘ (A.words v).get)
      (routedSlotMomenta σ t u ∘ (A.words v).get) l) + ∑ l, if owner l = v then η l else 0
    let p y l := pos (A.wordSlotsEquiv.symm l).1 (y _) (A.wordSlotsEquiv.symm l).2
    let β y l := jet (A.wordSlotsEquiv.symm l).1 (y _) (A.wordSlotsEquiv.symm l).2
    let left (e : Fin q) := Fin.castAdd n (Fin.castAdd q e)
    let right (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let ret (i : Fin n) := Fin.natAdd (q+q) i
    InfraredReciprocalMomentum total →
    (∀ t v, (∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) →
      InfraredReciprocalMomentum (charge t v) → F t v ≠ 0 → charge t v = 0) →
    (∑' y : (v : Fin r) → X v, ∑' x : {x : Fin r → (Fin 2 → ℤ) // x root = 0},
      let ξ : Fin (q+q) → JetLeg × (ℤ × ℤ) := Fin.append
        (fun e => ((jetBlackLabel (w (σ.symm e)), β y (left e)),
          (x.val (A.blackVertex e) 0, x.val (A.blackVertex e) 1) + p y (left e)))
        (fun e => ((jetWhiteLabel (w e), β y (right e)),
          (x.val (A.whiteVertex e) 0, x.val (A.whiteVertex e) 1) + p y (right e)))
      (Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (x.val v)) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (src l) (x.val (owner l) + offset l (y _)))) *
      (((∏ v, K v (y v)) *
        (jetSymbolPhase α u (p y ∘ ret) * jetWordMultiplier α (β y ∘ ret) u)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance
          (sourceRGShellPairing D (criticalComplexShells D z true j)).value ξ) σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          if total = 0 then
            let t := referenceWickAngularMomentum ∘ G.routeMomenta
              (fun v => a v + referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)) k
            (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, F t v
          else 0 := by
  intro G a src F total charge p β left right ret hTotal hExact
  let W (y : ∀ v, X v) :=
    (∏ v, K v (y v)) * (jetSymbolPhase α u (p y ∘ ret) * jetWordMultiplier α (β y ∘ ret) u)
  have hW : Summable (fun y => ‖W y‖) := by
    let C := ∑ b : Fin n → JetMultiIndex, ‖jetWordMultiplier α b u‖
    apply ((summable_prod_pi_of_summable (fun i y => ‖K i y‖) hK).mul_right C).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro y
    have hPhase : ‖jetSymbolPhase α u (p y ∘ ret)‖ = 1 := by simp [jetSymbolPhase, Complex.norm_exp]
    simp only [W, norm_mul, norm_prod, hPhase, one_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun b => ‖jetWordMultiplier α b u‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (β y ∘ ret))) (by positivity)
  let η' (l : Fin m) := src l
  have hCentre (v : Fin r) :
      (∑ l, if owner l = v then η' l else 0) =
        referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0) := by
    rw [referenceWickCenterMomentum_sum]
    apply Finset.sum_congr rfl
    intro l _
    split <;> simp_all [η', src, referenceWickCenterMomentum]
  have hIntegral := routeB_sourcedMatching_tsum_jets_eq_branchIntegral D z j hz A root σ w hc
    (fun y e => β y (left e)) (fun y e => β y (right e))
    (fun y e => ![(p y (left e)).1, (p y (left e)).2])
    (fun y e => ![(p y (right e)).1, (p y (right e)).2])
    a owner η' (fun y l => offset l (y (owner l))) W hW
  refine Eq.trans (Eq.trans ?_ hIntegral) ?_
  · apply tsum_congr
    intro y
    apply tsum_congr
    intro x
    simp only [η', W, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  · apply congrArg (((Equiv.Perm.sign σ : ℤ) : ℂ) * ·)
    apply integral_congr_ae
    filter_upwards with k
    simp_rw [hCentre]
    let a' (v : Fin r) := a v + referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
    let B (p : Fin q → ReferenceSamplingPlane) :=
      let t := referenceWickAngularMomentum ∘ p
      (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, F t v
    trans ∑ s : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
      B (G.imageRoute a' k s)
    · apply Finset.sum_congr rfl
      intro s _
      dsimp only [B]
      let π := A.routedSlotsEquiv d hd
      let E (v : Fin r) := finCongr (hd v).symm
      let p' (v : Fin r) (y : X v) := pos v y ∘ E v
      let β' (v : Fin r) (y : X v) := jet v y ∘ E v
      let ρ := G.imageRoute a' k s
      have hSlot (v : Fin r) (k : Fin (d v + 2)) :
          π ⟨v,k⟩ = (A.words v).get (E v k) := rfl
      have hInverse (l : Fin (q+q+n)) :
          π.symm l = ⟨(A.wordSlotsEquiv.symm l).1, (E _).symm (A.wordSlotsEquiv.symm l).2⟩ := by
        apply π.injective
        rw [π.apply_symm_apply, hSlot, Equiv.apply_symm_apply]
        exact (A.wordSlotsEquiv.apply_symm_apply l).symm
      have hPos (y : ∀ v, X v) (l : Fin (q+q+n)) :
          p' (π.symm l).1 (y _) (π.symm l).2 = p y l := by
        rw [hInverse]
        apply congrArg (pos _ (y _)) (Equiv.apply_symm_apply ..)
      have hJet (y : ∀ v, X v) (l : Fin (q+q+n)) :
          β' (π.symm l).1 (y _) (π.symm l).2 = β y l := by
        rw [hInverse]
        apply congrArg (jet _ (y _)) (Equiv.apply_symm_apply ..)
      have hVec (x y : ℤ × ℤ) : (![x.1,x.2] : Fin 2 → ℤ) - ![y.1,y.2] =
          ![(x-y).1,(x-y).2] := by
        funext i
        fin_cases i <;> rfl
      have h := routeB_sourcedWickBranch_eq_vertexSymbols D z j hz d π σ w α u ρ
        X K hK p' β' owner src offset
      dsimp only at h
      simp only [hPos, hJet, hSlot] at h
      refine Eq.trans ?_ (h.trans ?_)
      · apply tsum_congr
        intro y
        simp only [hVec, W, src, η', left, right, ret, ρ, a', G]
        ac_rfl
      · apply congrArg ((∏ e, criticalComplexShells D z true j (w e)
          (referenceWickAngularMomentum (ρ e))) * ·)
        apply Finset.prod_congr rfl
        intro v _
        apply tsum_congr
        intro y
        let labels := routedSlotLabels σ w α ∘ (A.words v).get
        let p₀ := routedSlotMomenta σ (referenceWickAngularMomentum ∘ ρ) u ∘ (A.words v).get
        let H := ∏ l : {l : Fin m // owner l = v},
          Complex.exp (referenceLatticeFourierPairing (src l.val) (offset l.val (l.property.symm ▸ y)))
        have hPhase : jetSymbolPhase (labels ∘ E v) (p₀ ∘ E v) (pos v y ∘ E v) =
            jetSymbolPhase labels p₀ (pos v y) := by
          unfold jetSymbolPhase
          have hSum := (E v).sum_comp (fun l =>
            (jetLabelSign (labels l) : ℂ) * (momentumPairing (p₀ l) (rgIntegerDisplacement (pos v y l)) : ℂ))
          exact congrArg (fun x : ℂ => Complex.exp (Complex.I * x)) hSum
        have hMultiplier :
            jetWordMultiplier (labels ∘ E v) (jet v y ∘ E v) (p₀ ∘ E v) =
            jetWordMultiplier labels (jet v y) p₀ :=
          (E v).prod_comp (fun l => jetLegMultiplier (labels l) (jet v y l) (p₀ l))
        change K v y * (jetSymbolPhase (labels ∘ E v) (p₀ ∘ E v) (pos v y ∘ E v) *
          jetWordMultiplier (labels ∘ E v) (jet v y ∘ E v) (p₀ ∘ E v)) * H =
          K v y * (jetSymbolPhase labels p₀ (pos v y) * jetWordMultiplier labels (jet v y) p₀) * H
        rw [hPhase, hMultiplier]
    · exact A.routeB_sourcedImageSum_eq_of_exactSymbols D z j hz root σ hc w α u owner η F
        hTotal hExact k

end TiltedIsing.Impl.RG
