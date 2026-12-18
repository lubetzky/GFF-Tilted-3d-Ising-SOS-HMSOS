-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformInherited
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildFee
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceFee

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsPhysicalMember
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # The fresh successor fee at the uniform tested prices -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem fresh_fee_collect
    {w w₀ g u a₀ self localPrice CMark halfLam cov covSelf Kcov p q r cap gap : ℝ}
    (arity : ENNReal) (hArity : arity ≠ ⊤)
    (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) (hg : 0 ≤ g) (hwg : w₀*g = w)
    (hu : 0 ≤ u) (ha₀ : 0 ≤ a₀) (hself : 0 ≤ self) (hlocal : 0 ≤ localPrice)
    (hCMark : 0 ≤ CMark) (hLam : 0 ≤ halfLam) (hcov : 0 ≤ cov)
    (hcovSelf : 0 ≤ covSelf) (hKcov : 0 ≤ Kcov) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hFee : ((4/3 : ℝ)*a₀ + 18*a₀*self + 18*a₀*localPrice + CMark*halfLam +
      cov*covSelf + cov*Kcov*localPrice)*u + (max 1 CMark + cov*Kcov)*(p*q*(r*arity.toReal)) ≤
      gap/2*cap) :
    (ENNReal.ofReal ((4/3 : ℝ)*a₀*u*w) + ENNReal.ofReal ((18*a₀*self)*u*w) +
      ((ENNReal.ofReal (w*(18*a₀*u)) * ENNReal.ofReal localPrice +
        ENNReal.ofReal (w₀*u) * ENNReal.ofReal (CMark*g) * ENNReal.ofReal halfLam) +
        ENNReal.ofReal p * (ENNReal.ofReal (w*q*max 1 CMark) * (ENNReal.ofReal r * arity)))) +
    (ENNReal.ofReal (cov*covSelf) * ENNReal.ofReal (w*u) +
      ENNReal.ofReal (cov*Kcov) *
        (ENNReal.ofReal (w*u) * ENNReal.ofReal localPrice +
          ENNReal.ofReal p * (ENNReal.ofReal (w*q) * (ENNReal.ofReal r * arity)))) ≤
      ENNReal.ofReal (gap * (w*cap) / 2) := by
  rw [← ENNReal.ofReal_toReal hArity]
  repeat' first
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = w * (((4/3 : ℝ)*a₀ + 18*a₀*self + 18*a₀*localPrice + CMark*halfLam +
      cov*covSelf + cov*Kcov*localPrice)*u + (max 1 CMark + cov*Kcov)*(p*q*(r*arity.toReal))) := by
        linear_combination CMark * u * halfLam * hwg
    _ ≤ w * (gap/2*cap) := mul_le_mul_of_nonneg_left hFee hw
    _ = _ := by ring

private theorem freshSuccessorMass_at_depth
    {D : KernelChart} {m : ℕ} (Q P : Item5PrescribedExpansion D) (hm : m ≠ 0)
    (hQ : SourceLaw Q.toPrimitive.initial) (J l j : ℕ) (hj : j = J + l)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ c₁ cΓ M κ τ b θ a₀ U : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ha₀ : 0 ≤ a₀)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) j)
    {c₁' cΓ' : ℝ} (hΓ : 0 ≤ cΓ') (B : ENNReal) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let ζ := 1 + (X.history j).2
    let ξ := 1 + (Y.history j).2
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := packet9RouteBSubwordWeight D.shell θ J m (some 0) * decay (1 / 4) ^ l
    let v := packet9RouteBSubwordWeight D.shell θ J m none * decay (1 / 4) ^ l
    let K := jetKernelOneStepSelfConstant * cΓ' / (b / (17 / 16)) ^ 2
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let R (unary : Bool) := item5RelativeOccurrenceRow (X.sourceWickAddresses Y j unary)
      (D.item5PositiveAddressTransport.wick X Y j unary m) F W κ b s t
    let cov (unary : Bool) := ∑' (u : Pt)
        (a : Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j unary (p.atAnchor 0)).Ix),
      if X.sourceWickMarkKind Y j unary (a.1.atAnchor 0) a.2 = .child then 0
        else R unary u a * packet9RelativeSourceTest A u a.1
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ' / b) ≤ 4 / 5 →
    JetKernelTreeShellControl (X.paired j) κ s c₁' (‖ζ‖ * cΓ') →
    packet9RouteBTailIncomingMass Q P A F κ b τ j (some (j + 1)) ≤ ENNReal.ofReal (w * U) →
    O * (∑' (p : InheritedGroupedColumn X Y j m pivot) (u : Pt),
      packet9InheritedColumnMassAt X Y j pivot A (R false) p u) ≤ B →
    packet9RouteBSuccessorFreshMass Q P A F κ b τ j none ≤
      (ENNReal.ofReal ((4 / 3 : ℝ) * a₀ * U * v) +
        ENNReal.ofReal ((18 * a₀ * K) * U * v) + B) +
      O * (cov true + cov false) := by
  subst j
  exact packet9_freshSuccessorMass_le_childBound_add_covarianceRows Q P hm hQ J l
    A F pivot (θ := θ) (U := U) (τ := τ) hκ hb ha₀ hD (c₁' := c₁') hΓ B

private theorem fresh_rows_of_admissible :
    ∃ Kcov : ℝ, 0 < Kcov ∧
    ∀ {D : KernelChart} (Q P : Item5PrescribedExpansion D)
      (J l : ℕ) (hJ : 0 < J)
      (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
      (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
      {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
      (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
        D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
      (hP : P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
      (hQ : Q.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
      (hPQ : P.DifferenceBudget Q κWide (2*b) ρ c₁ cΓ M 0 a₀
        (fun i => a₀ * decay (1/32)^i) (J+l))
      (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
      (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
      (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
      (hRate : (κ+τ) * Real.sqrt (Real.sqrt 2) ≤ θ*κWide)
      (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2*θ ≤ 1/4)
      (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9/100) (hsmall : Cz*δ^2 ≤ 1/96)
      (side : ℕ → ℝ) {B k K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
      (hside : ∀ q, 0 ≤ side q)
      (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ B*k)
      (hObs : k * infraredScale D.shell J < 2),
    let n := rest.length + 2
    let m := rest.length + 1
    let lam := c₁/cΓ
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ
    let L₀ := 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs) * (2*B)
    let L₁ := ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * a₀) * (2*B)
    let CMark := (Item5InputComponent.all.card : ℝ) *
      ((2*(6*b^2 + 5*b^4) + 2*M*b^2*(1+∑ a : Fin 2 × Fin 2, ‖D.unitJet a.1 a.2‖) +
        18*(B₀*δ))*a₀)
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ)+2)^(n+2) * (1/2 : ℝ)^r)
    let self := jetKernelOneStepSelfConstant * (2*cΓ) / (b/(17/16))^2
    let cov := (193/96 : ℝ)*a₀
    let covSelf := 8*jetKernelOneStepSelfConstant*cΓ/b^2
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1/4)^l
    (∀ q < m, side q + L₀ ≤ K ∧ 18*a₀*side q + L₁ ≤ K) →
    δo ≤ 1 → lam*δo ≤ 1 →
    (∀ q (slots : Fin (q+1) ↪o Fin n) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ (J+l) (some p) ≤
        ENNReal.ofReal (w q (some 0) * side q)) →
    packet9RouteBSuccessorFreshMass Q P A F κ b τ (J+l) none ≤
      (ENNReal.ofReal ((4/3 : ℝ)*a₀*side m*w m none) +
        ENNReal.ofReal ((18*a₀*self)*side m*w m none) +
        ((ENNReal.ofReal (w m none*(18*a₀*side m)) * ENNReal.ofReal (lam*δo/2) +
          ENNReal.ofReal (w m (some 0)*side m) * ENNReal.ofReal (CMark*(2:ℝ)^(-(1/32:ℝ)*J)) *
            ENNReal.ofReal (lam/2)) +
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)-2)*(max 1 (cΓ/c₁))^n) *
            (ENNReal.ofReal (w m none*K^n*max 1 CMark) *
              (ENNReal.ofReal ((max 1 lam)^(n+1)) * arity)))) +
      (ENNReal.ofReal (cov*covSelf) * ENNReal.ofReal (w m none*side m) +
        ENNReal.ofReal (cov*Kcov) *
          (ENNReal.ofReal (w m none*side m) * ENNReal.ofReal (lam*δo/2) +
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)-2)*(max 1 (cΓ/c₁))^n) *
              (ENNReal.ofReal (w m none*K^n) * (ENNReal.ofReal ((max 1 lam)^(n+1)) * arity)))) := by
  obtain ⟨Kcov, hKcov, hCovariance⟩ := packet9_freshCovarianceRows_le_of_subwordCaps
  refine ⟨Kcov, hKcov, ?_⟩
  intro D Q P J l hJ first second rest A F κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ
    hCommon hP hQ hPQ hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ hθ₂ hdegree hsmall
    side B k K hB hK hside hA hObs n m lam δo L₀ L₁ CMark arity self cov covSelf w
    hLower hδo hlam hIn
  generalize hDepth : J+l = depth at hP hQ hPQ hIn ⊢
  cases depth with
  | zero => omega
  | succ j =>
    let d := j+1
    have hj : j+1 = J+l := hDepth.symm
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let x := 1 + (P.history d).2
    let y := 1 + (Q.history d).2
    let a := a₀ * decay (1/32)^d
    let s := infraredScale D.shell d
    let g := (2 : ℝ)^(-(1/32 : ℝ)*J)
    have hb' : 0 < b := zero_lt_one.trans_le hb
    have hκWide : κ ≤ κWide := calc
      _ ≤ κ+τ := le_add_of_nonneg_right hτ
      _ ≤ (κ+τ)*Real.sqrt (Real.sqrt 2) :=
        le_mul_of_one_le_right (by positivity)
          (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))
      _ ≤ θ*κWide := hRate
      _ ≤ _ := mul_le_of_le_one_left hWide (by linarith only [hθ₂])
    obtain ⟨hSrcP, hxlo, hxhi, _, _, _, ⟨hTreeP⟩, hPairedP⟩ :=
      packet9RouteB_successorShell_of_admissible P d hP hκ hκWide hb' hΓ.le hdegree hsmall
    obtain ⟨hSrcQ, hylo, hyhi, _, _, _, _, hPairedQ⟩ :=
      packet9RouteB_successorShell_of_admissible Q d hQ hκ hκWide hb' hΓ.le hdegree hsmall
    have hxPos : 0 < ‖x‖ := (by norm_num : (0:ℝ) < 95/96).trans_le hxlo
    obtain ⟨_, hUnary, hChild, _, _⟩ :=
      packet9_uniformDegreeReserves hb' hΓ.le hdegree hxlo hxhi hylo hyhi
    obtain ⟨_, _, hCov, _, _⟩ :=
      packet9_uniformDegreeReserves hb' hΓ.le hdegree hylo hyhi hxlo hxhi
    have hChild' : (17/16:ℝ) * (1/Real.sqrt (2*‖x‖) +
        4*(Real.sqrt ((2*cΓ)/‖x‖)/b)) ≤ 1 :=
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 17/16)).trans
        (by convert hChild using 1 <;> ring)
    have hXPair : X.paired d = P.toPrimitive.paired d := ite_eq_right (Nat.lt_irrefl _)
    have hTree : JetKernelTreeShellControl (X.paired d) κ s (2*c₁) (‖x‖*(2*cΓ)) := by
      rw [hXPair]
      change JetKernelTreeShellControl (rescalePairing (P.oldPair d) x) κ s (2*c₁) (‖x‖*(2*cΓ))
      exact (rescalePairing_shellControl hTreeP x ‖x‖ hxPos le_rfl).monoConst
        (mul_le_mul_of_nonneg_right (hxhi.trans (by norm_num)) h₁.le)
        (mul_le_mul_of_nonneg_left (by linarith only [hΓ.le]) hxPos.le)
    have hOld (Z : Item5PrescribedExpansion D)
        (hZ : Z.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) :
        D.item5ShellControl d (Z.oldPair d) κWide (2*c₁) (2*cΓ) M := by
      have h := D.item5ShellControl_rescale_of_norm_le d
        (hZ.2.2.2.2.2.2 d le_rfl).2.2.2.2 (1:ℂ) (K := 2) (by norm_num) (by norm_num)
      simpa only [item5_rescalePairing_one] using h
    have ha : 0 ≤ a := by unfold a; positivity [decay_pos (1/32:ℝ)]
    have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
    have hLeg (axis : Option (Fin 2)) (leg : JetLeg) :
        0 ≤ item5CenteredLegCost (M*s) s axis leg := by
      cases axis <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
    have hRel : P.RelativePairing Q d κWide (2*c₁) (2*cΓ) M a := by
      intro α β hAxes
      obtain ⟨hLine, hEntry⟩ := (hPQ.2.2.2 d le_rfl).2.2.2 α β hAxes
      refine ⟨fun u v => ⟨(hLine u v).1, (hLine u v).2.trans ?_⟩, fun u v => (hEntry u v).trans ?_⟩
      · gcongr <;> first | exact hLeg _ _ | linarith only [h₁]
      · gcongr <;> first | exact hLeg _ _ | linarith only [hΓ]
    have hSource (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
        ∀ e u v, ‖Z.source d e u v‖ ≤ Cs := by
      rcases hZ with rfl | rfl
      · intro e u v
        change ‖(if d < d then Q.source d else P.source d) e u v‖ ≤ Cs
        rw [if_neg (Nat.lt_irrefl d)]
        exact hSrcP e u v
      · intro e u v
        change ‖(if d < d+1 then Q.source d else P.source d) e u v‖ ≤ Cs
        rw [if_pos (Nat.lt_succ_self d)]
        exact hSrcQ e u v
    have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
    have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
    have hCMark : 0 ≤ CMark := by dsimp [CMark]; positivity
    have hLoc := packet9_observationLocalPrice_le D.shell J l hB (le_rfl : B*k ≤ B*k) hObs
    rw [hDepth] at hLoc
    have hLoc₀ : 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * s * Cs * (B*k)) ≤
        L₀ * decay (1/4)^l := by
      calc
        _ = (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs)) * (s * (B*k)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hLoc (by positivity)).trans_eq (by dsimp [L₀]; ring)
    have hLoc₁ : (Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * s * a₀ * (B*k) ≤
        L₁ * decay (1/4)^l := by
      calc
        _ = ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * a₀) * (s * (B*k)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hLoc (by positivity)).trans_eq (by dsimp [L₁]; ring)
    have hCard : ((Item5CenteredState.selection D d []).card : ℝ) ≤
        (Item5InputComponent.all.card : ℝ) := by
      exact_mod_cast (by
        unfold Item5CenteredState.selection
        split
        · exact le_rfl
        · exact Finset.card_le_card (by simp [Item5InputComponent.all]) :
          (Item5CenteredState.selection D d []).card ≤ Item5InputComponent.all.card)
    have hCost := mul_le_mul_of_nonneg_right hCard
      (show 0 ≤ (2*(6*b^2 + 5*b^4) + 2*M*b^2*(1+∑ a : Fin 2 × Fin 2, ‖D.unitJet a.1 a.2‖) +
        18*(B₀*δ))*a₀ by positivity)
    have hRatio : (2*c₁)/(2*cΓ) = lam := by dsimp [lam]; field_simp
    have hRatio' : (2*cΓ)/(2*c₁) = cΓ/c₁ := by field_simp
    have hc := packet9_freshChildBranch_le_of_subwordCaps P Q J l j hj first second rest A F
      (fun _ c => c.pivot) hCommon hP hQ hPQ hδ hδε hB₀ ha₀
      hκ hb hτ hM (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity)
      hRate hWide hθ hθ₂ side K L₀ L₁ Cs (B*k) CMark hK hL₀ hL₁ hCs hCMark hside hLower hA
    dsimp only at hc
    simp only [KernelChart.z, Fin.val_last, hRatio, hRatio'] at hc
    have hxHist : 1 + (X.history d).2 = x := by
      change 1 + (if d < d then Q.history d else P.history d).2 = x
      rw [if_neg (Nat.lt_irrefl d)]
    have hyHist : 1 + (Y.history d).2 = y := by
      change 1 + (if d < d+1 then Q.history d else P.history d).2 = y
      rw [if_pos (Nat.lt_succ_self d)]
    have hPairedX : D.item5ShellControl d (X.paired d) κWide (2*c₁) (2*cΓ) M :=
      by rw [hXPair]; exact hPairedP
    have hxlo' : 95/96 ≤ ‖1 + (X.history d).2‖ := by rw [hxHist]; exact hxlo
    have hxhi' : ‖1 + (X.history d).2‖ ≤ 97/96 := by rw [hxHist]; exact hxhi
    have hylo' : 95/96 ≤ ‖1 + (Y.history d).2‖ := by rw [hyHist]; exact hylo
    have hyhi' : ‖1 + (Y.history d).2‖ ≤ 97/96 := by rw [hyHist]; exact hyhi
    have hChild'' : (17/16:ℝ) *
        (1/Real.sqrt (2*‖1 + (X.history d).2‖) +
        4*(Real.sqrt ((2*cΓ)/‖1 + (X.history d).2‖)/b)) ≤ 1 := by
      rw [hxHist]; exact hChild'
    have child := hc hSource hPairedX hxlo' hxhi' hylo' hyhi' hChild'' hδo hlam hLoc₀ hLoc₁ hCost hIn
    have hv := hCovariance P Q J l j hj first second rest A F (fun _ c => c.pivot)
      hCommon hP hQ hPQ hδ hδε hB₀ ha₀ hκ hb hτ hM hsmall hΓ hdegree
      (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity) hRate hWide hθ hθ₂
      side K L₀ Cs (B*k) hK hL₀ hCs hside (fun q hq => (hLower q hq).1) hA
    dsimp only at hv
    simp only [hRatio, hRatio'] at hv
    have covariance := hv (hSource Y (Or.inr rfl)) (hOld P hP) (hOld Q hQ)
      hPairedP hPairedQ hRel hCov hδo hlam hLoc₀ (fun q slots => hIn q slots _)
    have hBranch := freshSuccessorMass_at_depth Q P
      (m := m) (Nat.succ_ne_zero rest.length) hQ.2.2.1 J l d hj A F (fun _ c => c.pivot)
      (θ := θ) (U := side m) (τ := τ) hκ hb' ha₀ hPQ (c₁' := 2*c₁) (cΓ' := 2*cΓ)
      (by positivity)
      ((ENNReal.ofReal (w m none * (18*a₀*side m)) * ENNReal.ofReal (lam*δo/2) +
        ENNReal.ofReal (w m (some 0)*side m) * ENNReal.ofReal (CMark*g) * ENNReal.ofReal (lam/2)) +
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)-2) * (max 1 (cΓ/c₁))^n) *
          (ENNReal.ofReal (w m none * K^n * max 1 CMark) *
            (ENNReal.ofReal ((max 1 lam)^(n+1)) * arity)))
    dsimp only at hBranch
    have ht : infraredScale D.shell (j.succ+1) = infraredScale D.shell j.succ / 2 :=
      infraredScale_succ D.shell j.succ
    rw [ht] at hBranch
    let slots := (OrderIso.refl (Fin n)).toOrderEmbedding
    have hFull := hIn m slots (d+1)
    change packet9RouteBTailIncomingMass Q P A F κ b τ d (some (d+1)) ≤ _ at hFull
    have hUnary' : (17/16:ℝ) * (1/Real.sqrt (2*‖1 + (X.history d).2‖) +
        Real.sqrt (2*cΓ)/b) ≤ 4/5 := by
      rw [hxHist]; exact hUnary
    have hTree' : JetKernelTreeShellControl (X.paired d) κ s (2*c₁) (‖1 + (X.history d).2‖*(2*cΓ)) := by
      rw [hxHist]; exact hTree
    have hf := hBranch hxlo' hylo' hxhi' hUnary' hTree' hFull
    as_aux_lemma =>
      refine (hf ?_).trans ?_
      · exact child
      · exact add_le_add le_rfl covariance

/-- The fresh marked successor spends a single common fee for the
divisor, selected child, line and cofactor rows at the current shell.
Its forcing coefficient uses only the unmarked cap at the full order. -/
theorem packet9RouteB_freshFee_of_admissible :
    ∃ Kcov : ℝ, 0 < Kcov ∧
    ∀ {D : KernelChart} (Q P : Item5PrescribedExpansion D)
      (J l : ℕ) (hJ : 0 < J)
      (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
      (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
      {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
      (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
        D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
      (hP : P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
      (hQ : Q.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
      (hPQ : P.DifferenceBudget Q κWide (2*b) ρ c₁ cΓ M 0 a₀
        (fun i => a₀ * decay (1/32)^i) (J+l))
      (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
      (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
      (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
      (hRate : (κ+τ) * Real.sqrt (Real.sqrt 2) ≤ θ*κWide)
      (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2*θ ≤ 1/4)
      (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9/100) (hsmall : Cz*δ^2 ≤ 1/96)
      (side cap : ℕ → ℝ) {B k K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
      (hside : ∀ q, 0 ≤ side q) (hcap : ∀ q, 0 ≤ cap q)
      (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ B*k)
      (hObs : k * infraredScale D.shell J < 2),
    let n := rest.length + 2
    let m := rest.length + 1
    let lam := c₁/cΓ
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ
    let L₀ := 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs) * (2*B)
    let L₁ := ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * a₀) * (2*B)
    let CMark := (Item5InputComponent.all.card : ℝ) *
      ((2*(6*b^2 + 5*b^4) + 2*M*b^2*(1+∑ a : Fin 2 × Fin 2, ‖D.unitJet a.1 a.2‖) +
        18*(B₀*δ))*a₀)
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ)+2)^(n+2) * (1/2 : ℝ)^r)
    let V := (2 : ℝ)^((n : ℝ)-2) * (max 1 (cΓ/c₁))^n * K^n *
      ((max 1 lam)^(n+1) * arity.toReal)
    let self := jetKernelOneStepSelfConstant * (2*cΓ) / (b/(17/16))^2
    let cov := (193/96 : ℝ)*a₀
    let covSelf := 8*jetKernelOneStepSelfConstant*cΓ/b^2
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1/4)^l
    (∀ q < m, side q + L₀ ≤ K ∧ 18*a₀*side q + L₁ ≤ K) →
    δo ≤ 1 → lam*δo ≤ 1 →
    ((4/3 : ℝ)*a₀ + 18*a₀*self + 18*a₀*(lam*δo/2) + CMark*(lam/2) +
      cov*covSelf + cov*Kcov*(lam*δo/2)) * side m + (max 1 CMark + cov*Kcov)*V ≤
      (decay (1/4)-decay (3/4))/2 * cap m →
    (∀ q (slots : Fin (q+1) ↪o Fin n) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ (J+l) (some p) ≤
        ENNReal.ofReal (w q (some 0) * side q)) →
    packet9RouteBSuccessorFreshMass Q P A F κ b τ (J+l) none ≤
      ENNReal.ofReal ((decay (1/4)-decay (3/4)) * (w m none * cap m) / 2) := by
  obtain ⟨Kcov, hKcov, hRows⟩ := fresh_rows_of_admissible
  refine ⟨Kcov, hKcov, ?_⟩
  intro D Q P J l hJ first second rest A F κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ
    hCommon hP hQ hPQ hδ hδε ha₀ hB₀ hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ hθ₂ hdegree hsmall
    side cap B k K hB hK hside _ hA hObs n m lam δo L₀ L₁ CMark arity V self cov covSelf w
    hLower hδo hlam hFee hIn
  have hRows := hRows Q P J l hJ first second rest A F hCommon hP hQ hPQ hδ hδε ha₀ hB₀
    hκ hb hτ hM hCs h₁ hΓ hRate hWide hθ hθ₂ hdegree hsmall side hB hK hside hA hObs hLower hδo hlam hIn
  let g := (2:ℝ)^(-(1/32:ℝ)*J)
  have hCMark : 0 ≤ CMark := by dsimp [CMark]; positivity

  have hw₀ t : 0 ≤ w m t := by
    unfold w packet9RouteBSubwordWeight
    have hs : 0 ≤ infraredScale D.shell J := div_nonneg D.shell.dStar.property.le (by positivity)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs _) (by split <;> positivity))
      (pow_nonneg (decay_pos _).le _)
  have hw := hw₀ none
  have hw' := hw₀ (some 0)
  have hwg : w m (some 0) * g = w m none := by
    unfold w g packet9RouteBSubwordWeight
    simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false, mul_one]
    ring
  have hArity : arity ≠ ⊤ := (Env.allocationArity_tsum_lt_top n).ne
  have hδo₀ : 0 ≤ δo := by
    exact mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hlam₀ : 0 ≤ lam := div_nonneg h₁.le hΓ.le
  have hself : 0 ≤ self := by dsimp [self]; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hcovSelf : 0 ≤ covSelf := by dsimp [covSelf]; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hcov : 0 ≤ cov := by dsimp [cov]; positivity
  exact hRows.trans (fresh_fee_collect arity hArity hw hw' (Real.rpow_nonneg (by norm_num) _) hwg
    (hside m) ha₀ hself (by positivity) hCMark (by positivity) hcov hcovSelf hKcov.le
    (by positivity) (by positivity) (by positivity) hFee)

end TiltedIsing.Impl.RG.Weak51
end
