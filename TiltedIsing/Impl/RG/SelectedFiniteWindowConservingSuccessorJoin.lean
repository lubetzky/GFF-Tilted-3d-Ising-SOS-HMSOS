-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointSectorSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorSectorPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapChecklist
public import TiltedIsing.Impl.RG.SelectedFiniteWindowConservingMarkedSuccessor

/-! # The ordered sector reads on the assembled receiving table -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The signed read of one restricted sector of the prepared amplitude
history. Transfers and colours carry the same ordered source slots. -/
@[expose] noncomputable def finiteWindowRestrictedPreparedRead
    (w : Window) (g : ℝ) (j : ℕ) (a : Fin 3 → Bool → ℂ)
    (m : ℕ) (v : ∀ q : SectorWord m, VM q.1 m) : Prop :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let P := packet7C3Parameters w.D
  let Q := nativeReceivingLowModeProjection c w.L j
  let b := basis (irDim c w.L)
  ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ),
    (∀ i, packet8ProfileFourier B (P.chart (packet7C3WardPeriodicMode w.L (q i))) = 1) →
    let K (i : Fin m) (χ : Bool) := a (col i) χ • ((w.L : ℂ) • B)
    ∀ u, u.Nonempty →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q l)) →
      (∀ X, b.coord u (Q X) = b.coord u X) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          q (v ⟨p.1.val,p.2,col⟩)))
        (gmt20MixedDerivative (fun t : Fin m → ℂ => b.coord u (Q (gmt20NativeShellInput P c w.L (zAt w g j)
          (logNormalized (packet9PilotAmplitudeHistory w g K
            (fun l e => t l * if e.2.1.val - e.1.val = q l then (w.L : ℂ) else 0) j))))))

private theorem hasSum_of_same_words {I : Type*} {W : I → Type*}
    (read : ∀ p, W p → ℂ) (U V : ∀ p, W p) (d : ℂ) (h : HasSum (fun p => read p (V p)) d)
    (hEq : ∀ p, U p = V p) : HasSum (fun p => read p (U p)) d :=
  h.congr_fun fun p => congrArg (read p) (hEq p)

/-- The ordinary part of the assembled table is read on the actual
staged physical trajectory. The two marked reads give the other
restrictions needed for the ordered allocating derivative. -/
theorem P267ConservingSectorJetsAt.of_fullTransfer_and_restrictedMarks
    (w : Window) (g : ℝ) (j : ℕ) (hj : j < jointStop w) (a : Fin 3 → Bool → ℂ)
    (u : ℕ → ∀ q : SectorWord 0, VM q.1 0)
    (hOrd : StagedOrdinaryFullTransfer w g u)
    (v : ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val)
    (hZero : ∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j w.L)
    (hReg : ∀ (B : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((w.L : ℂ) • B)) (packet9InitialDensity w.D g)) (jointStop w))
    (hV : v 0 = u j)
    (hMark : ∀ (m : Fin 3), 0 < m.val → finiteWindowRestrictedPreparedRead w g j a m.val (v m)) :
    P267ConservingSectorJetsAt w g j (finiteWindowWordsFromSectors v) a := by
  classical
  apply P267ConservingSectorJetsAt.of_restrictedFlatJets w g j hj.le _ a hReg
  intro n hn B col q hB k hk _ _ hMask hConserve
  have hn' : n < 3 := by omega
  cases n with
  | zero =>
    rw [gmt20MixedDerivative,iteratedFDeriv_zero_apply]
    have hA : (fun (i : Fin 0) (e : PilotEntry w) => (0 : Fin 0 → ℂ) i *
        if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) = 0 := Subsingleton.elim _ _
    rw [hA,hZero,hMask]
    have hq : q = Fin.elim0 := Subsingleton.elim _ _
    have hc : col = Fin.elim0 := Subsingleton.elim _ _
    subst q
    subst col
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val 0) :=
      (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 μ)
    refine hasSum_of_same_words read (fun p => finiteWindowWordsFromSectors v p.1.val 0 p.2 Fin.elim0)
      (fun p => u j ⟨p.1.val,p.2,Fin.elim0⟩) _ ((hOrd j hj).2 k) ?_
    intro p
    rw [finiteWindowWordsFromSectors,dite_eq_left hn']
    exact congrFun hV ⟨p.1.val,p.2,Fin.elim0⟩
  | succ n =>
    have h := hMark ⟨n+1,hn'⟩ (Nat.succ_pos _) B col q hB k hk hConserve hMask
    let read (p : SelectedScalarInputWord) (μ : VM p.1.val (n+1)) :=
      (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) q μ)
    refine hasSum_of_same_words read (fun p => finiteWindowWordsFromSectors v p.1.val (n+1) p.2 col)
      (fun p => v ⟨n+1,hn'⟩ ⟨p.1.val,p.2,col⟩) _ h ?_
    intro p
    rw [finiteWindowWordsFromSectors,dite_eq_left hn']

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
