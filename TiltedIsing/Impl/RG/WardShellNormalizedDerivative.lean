-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardShellWeightDerivative
public import TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.RG.WardShellWeightDerivative
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Propagation of the three marks through one normalized shell -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

/-- The prepared derivatives propagate through the normalized Wick
logarithm as the next three Ward marks. The derivatives and evenness
are needed only in a source neighbourhood of zero. -/
theorem packet8WardShellNormalized_derivatives_of_preparedJets {m : ℕ}
    (C : Fin m → ℂ) (U : ℂ → ℂ → Alg m) (A : ℂ → Alg m) (B M : Alg m)
    (hLeft : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => U s t) (A t) 0 ∧
      scalarPart (U 0 t) = 0 ∧ scalarPart (A t) = 0 ∧ Commute (U 0 t) (A t))
    (hEven : ∀ᶠ t : ℂ in 𝓝 0, Packet9ReferenceEven (U 0 t) ∧ Packet9ReferenceEven (A t))
    (hRight : HasDerivAt (U 0) B 0) (hB : scalarPart B = 0)
    (hCommB : Commute (U 0 0) B) (hMixed : HasDerivAt A M 0)
    (hAB : Commute (A 0) B) :
    let Y (s t : ℂ) := partialWick C (expTrunc (substitute (U s t)))
    let W := packet7C3IntegrateMarks C (U 0 0) (A 0, B, M)
    scalarPart W.ordinary ≠ 0 →
      HasDerivAt (fun s => logNormalized (Y s 0)) W.normalizedMarks.1 0 ∧
      HasDerivAt (fun t => logNormalized (Y 0 t)) W.normalizedMarks.2.1 0 ∧
      HasDerivAt (fun t => deriv (fun s => logNormalized (Y s t)) 0)
        W.normalizedMarks.2.2 0 := by
  classical
  intro Y W hVac
  let Q := (partialWick C).toContinuousLinearMap
  let S := (substitute (m := m)).toLinearMap.toContinuousLinearMap
  let V (t : ℂ) := Q (expTrunc (substitute (U 0 t)) * substitute (A t))
  have hRaw : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun s => Y s t) (V t) 0 := by
    filter_upwards [hLeft] with t ⟨hL, h₀, hA, hCA⟩
    exact Q.hasFDerivAt.comp_hasDerivAt 0 (expTrunc_hasDerivAt_of_commute
      (S.hasFDerivAt.comp_hasDerivAt 0 hL)
      ((scalarPart_substitute _).trans h₀) ((scalarPart_substitute _).trans hA)
      (hCA.map substitute))
  obtain ⟨_, hYright, hYmix⟩ :=
    packet8WardShellWeight_derivatives_of_preparedJets C U A B M hLeft hRight hB hCommB hMixed hAB
  have hV' : HasDerivAt V W.mixed 0 :=
    hYmix.congr_of_eventuallyEq (hRaw.mono fun _ h => h.deriv.symm)
  have hOrdEven : ∀ᶠ t in 𝓝 (0 : ℂ), Packet9ReferenceEven (Y 0 t) :=
    hEven.mono fun _ h => packet9ReferenceWick_even _
      (packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even h.1))
  have hVzeroEven : Packet9ReferenceEven (V 0) := by
    obtain ⟨hU, hA⟩ := hEven.self_of_nhds
    change Packet9ReferenceEven (partialWick C
      (expTrunc (substitute (U 0 0)) * substitute (A 0)))
    apply packet9ReferenceWick_even
    have h₁ := packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even hU)
    have h₂ := packet9ReferenceSubstitute_even hA
    unfold Packet9ReferenceEven at h₁ h₂ ⊢
    rw [map_mul, h₁, h₂]
  let good (t : ℂ) := HasDerivAt (fun s => Y s t) (V t) 0 ∧ Packet9ReferenceEven (Y 0 t)
  have hGood : ∀ᶠ t in 𝓝 (0 : ℂ), good t := hRaw.and hOrdEven
  have hGood₀ : good 0 := hGood.self_of_nhds
  let Y' (s t : ℂ) := if good t then Y s t else 0
  let V' (t : ℂ) := if good t then V t else 0
  have hY'₀ (s : ℂ) : Y' s 0 = Y s 0 := ite_eq_left hGood₀
  have hV'₀ : V' 0 = V 0 := ite_eq_left hGood₀
  have hL' (t : ℂ) : HasDerivAt (fun s => Y' s t) (V' t) 0 := by
    by_cases ht : good t
    · simpa only [Y', V', ite_eq_left ht] using ht.1
    · simp only [Y', V', ite_eq_right ht]
      exact hasDerivAt_const (x := (0 : ℂ)) (0 : Alg m)
  have hC' (t : ℂ) : Commute (Y' 0 t) (V' t) := by
    by_cases ht : good t
    · simpa only [Y', V', ite_eq_left ht] using ht.2.commute (V t)
    · simp only [Y', V', ite_eq_right ht, Commute.refl]
  have hR' : HasDerivAt (Y' 0) W.right 0 :=
    hYright.congr_of_eventuallyEq (hGood.mono fun _ ht => ite_eq_left ht)
  have hM' : HasDerivAt V' W.mixed 0 :=
    hV'.congr_of_eventuallyEq (hGood.mono fun _ ht => ite_eq_left ht)
  have hCB' : Commute (Y' 0 0) W.right := hY'₀ 0 ▸ hGood₀.2.commute _
  have hAB' : Commute (V' 0) W.right := hV'₀ ▸ hVzeroEven.commute _
  have hVac' : scalarPart (Y' 0 0) ≠ 0 := hY'₀ 0 ▸ hVac
  have hW : (⟨Y' 0 0, V' 0, W.right, W.mixed⟩ : Packet7C3MarkedWeight m) = W := by
    rw [hY'₀, hV'₀]
    rfl
  have h := normalizedWickLog_derivatives_of_twoLabels Y' V' W.right W.mixed hL' hR' hM'
    hC' hCB' hAB' hVac'
  change HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Y' 0 0, V' 0, W.right, W.mixed⟩).1 0 ∧
    HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Y' 0 0, V' 0, W.right, W.mixed⟩).2.1 0 ∧
    HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Y' 0 0, V' 0, W.right, W.mixed⟩).2.2 0 at h
  rw [hW] at h
  refine ⟨h.1.congr_of_eventuallyEq (Eventually.of_forall fun s => congrArg _ (hY'₀ s).symm),
    h.2.1.congr_of_eventuallyEq (hGood.mono fun _ ht => congrArg _ (ite_eq_left ht).symm), ?_⟩
  apply h.2.2.congr_of_eventuallyEq
  exact hGood.mono fun t ht => congrArg (fun f : ℂ → Alg m => deriv f 0)
    (funext fun s => congrArg logNormalized (show Y' s t = Y s t from ite_eq_left ht).symm)

end TiltedIsing.Impl.RG.Weak51
