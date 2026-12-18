-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4NormalEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryLift
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootValueEnvelope

import Mathlib.Tactic

/-! # Reconstructing the signed ordinary sums on the marked reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Finite masses on the canonical addresses imply the two signed sum
identities for any Banach lifts of those same terms. The address equivalence
is the one used in the prescribed recursion. -/
theorem Item4Pencil.ordinarySums_of_addressedMass
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x : Item4EndpointCoordinates D.p Qin J)
    (F T : Item4RootIx J → JetKernelTreeFullSpace D.p Qout)
    (hκ : 0 < Qout.κ) (hb : 1 ≤ Qout.ρ) (hs : Qout.s = infraredScale D.shell (J + 1))
    (hv : ∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let O := D.item4AddressedOut V u g
    let s := infraredScale D.shell
    let U₀ := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V)
    (∀ k ≤ J, ‖(u k).2‖ ≤ 1 / 96) →
    (∑' i, wickJoinedNormAt (U₀.term i) Qout.κ Qout.ρ (s 0)) < ⊤ →
    (∀ k ≤ J, ∃ c d : ℝ, Nonempty (JetKernelTreeShellControl (g k) Qout.κ (s k) c d)) →
    (∀ k ≤ J, (∑' i : Item4RootIx k, ((O k).term i).normAt Qout.κ Qout.ρ (s (k + 1))) < ⊤ ∧
      (∑' i : Item4RootIx k, wickJoinedNormAt (D.rem (k + 1) ((O k).term i))
        Qout.κ Qout.ρ (s (k + 1))) < ⊤) →
    (∀ i, (F i).val = (P.roots x).term i ∧
      (T i).val = D.rem (J + 1) ((P.roots x).term i)) →
    (∑' i, F i).val = P.action x ∧
      (∑' i, T i).val = D.rem (J + 1) (P.action x) := by
  intro a u g V O s U₀ hz hInit hShell hMass hL
  let D' := D.item4Rebase P.history
  let g' := D'.primitivePencilPair u P.covarianceDirection a.1.covariance
  let K := x.endpoint.smul (P.activity : ℂ)
  let V' := P.V.add (K.smul a.1.1)
  have hV : V' = V := by
    change P.V.add (K.smul 1) = P.V.add K
    rw [JetKernel.oneStep_smul_one]
  let A (k : ℕ) := D.pairedRootOut V u g k
  let A' (k : ℕ) := D'.pairedRootOut V' u g' k
  have hu (k : ℕ) (hk : k ≤ J) : 1 + (u k).2 ≠ 0 := by
    intro he
    have h := hz k hk
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
    norm_num at h
  have hPair (k : ℕ) (hk : k ≤ J) : g' k = g k :=
    D.item4Rebase_pencilPair P.history u P.covarianceDirection a.1.covariance k (hu k hk)
  have hRoot (k : ℕ) (hk : k ≤ J) : A k = A' k := by
    change A k = D'.pairedRootOut V' u g' k
    rw [hV]
    exact D.item4PairedRootOut_eq_rebased V P.history u P.covarianceDirection a.1.covariance k
      (fun l hl => hu l (hl.trans hk))
  have hMassA (k : ℕ) (hk : k ≤ J) :
      (∑' i, ((A k).term i).normAt Qout.κ Qout.ρ (s (k + 1))) < ⊤ ∧
      (∑' i, wickJoinedNormAt (D.rem (k + 1) ((A k).term i)) Qout.κ Qout.ρ (s (k + 1))) < ⊤ := by
    let e : Item4RootIx k ≃ (A k).Ix := (Equiv.cast (D.pairedRootOut_ix V u g k)).symm
    constructor
    · exact (e.tsum_eq (fun i => ((A k).term i).normAt Qout.κ Qout.ρ (s (k + 1)))).symm.trans_lt
        ((hMass k hk).1 : (∑' i, ((A k).term (e i)).normAt Qout.κ Qout.ρ (s (k + 1))) < ⊤)
    · exact (e.tsum_eq (fun i => wickJoinedNormAt (D.rem (k + 1) ((A k).term i))
        Qout.κ Qout.ρ (s (k + 1)))).symm.trans_lt
          ((hMass k hk).2 : (∑' i, wickJoinedNormAt (D.rem (k + 1) ((A k).term (e i)))
            Qout.κ Qout.ρ (s (k + 1))) < ⊤)
  have hMassA' (k : ℕ) (hk : k ≤ J) :
      (∑' i, ((A' k).term i).normAt Qout.κ Qout.ρ (s (k + 1))) < ⊤ ∧
      (∑' i, wickJoinedNormAt (D.rem (k + 1) ((A' k).term i)) Qout.κ Qout.ρ (s (k + 1))) < ⊤ := by
    rw [← hRoot k hk]
    exact hMassA k hk
  have hShell' (k : ℕ) (hk : k ≤ J) :
      ∃ c d : ℝ, Nonempty (JetKernelTreeShellControl (g' k) Qout.κ (s k) c d) := by
    rw [hPair k hk]
    exact hShell k hk
  have hInit' : (∑' i, wickJoinedNormAt
      ((D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V')).term i) Qout.κ Qout.ρ (s 0)) < ⊤ := by
    rw [hV]
    exact hInit
  obtain ⟨F', T', hL', _, _, _, hF', hT'⟩ := D.item4OrdinaryLift_of_prefixMass P.V
    K P.history P.covarianceDirection J a Qout hκ hb hs hv hz hInit'
    hShell' (fun k hk => (hMassA' k hk).1) (fun k hk => (hMassA' k hk).2)
  let R' := D.item4AddressedOut V' u g J
  have hTerm (i : Item4RootIx J) : R'.term i = (P.roots x).term i :=
    congrArg (fun Z => (D.item4AddressedOut Z u g J).term i) hV
  have hL'' (i : Item4RootIx J) : (F' i).val = (P.roots x).term i ∧
      (T' i).val = D.rem (J + 1) ((P.roots x).term i) :=
    ⟨(hL' i).1.trans (hTerm i), (hL' i).2.trans (congrArg (D.rem (J + 1)) (hTerm i))⟩
  have hF : F = F' := funext fun i => Subtype.ext ((hL i).1.trans (hL'' i).1.symm)
  have hT : T = T' := funext fun i => Subtype.ext ((hL i).2.trans (hL'' i).2.symm)
  rw [hF, hT]
  exact ⟨hF', hT'⟩

/-- Assemble the normal reserve from the common outer ordinary lifts
and the marked operators on the inner ball. The ordinary derivative
majorants are obtained by Cauchy's estimate on the larger ball. -/
theorem Item4Pencil.normalReserve_of_signedLifts
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout J) {R r : ℝ} (hr : r < R)
    (hDiff : ∀ i, DifferentiableOn ℂ (L.value i) (ball 0 R) ∧
      DifferentiableOn ℂ (L.trim i) (ball 0 R))
    (hVal : ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) R, ∀ i,
      (L.value i x).val = (P.roots x).term i ∧
      (L.trim i x).val = D.rem (J + 1) ((P.roots x).term i))
    (wV : Item4RootIx J → ℝ) (hwV : Summable wV)
    (hV : ∀ x ∈ ball 0 R, ∀ i, ‖L.value i x‖ + ‖L.trim i x‖ ≤ wV i)
    (wM : Item4MarkedIx D J → ℝ) (hwM : Summable wM)
    (hM : ∀ x ∈ ball 0 r, ∀ a,
      (∀ v, (L.marked a x v).val = P.mark x v a ∧
        (L.trimMarked a x v).val = D.rem (J + 1) (P.mark x v a)) ∧
      ‖L.marked a x‖ + ‖L.trimMarked a x‖ ≤ wM a)
    (hSigned : ∀ x ∈ ball 0 r,
      (L.action x).val = P.action x ∧
      (L.remainder x).val = D.rem (J + 1) (P.action x)) :
    P.NormalReserve L R r := by
  obtain ⟨w, hw, hn⟩ := L.ordinaryEnvelope_of_outer hr hDiff wV hwV hV
  exact ⟨hDiff, hVal, Sum.elim w wM, Summable.sum _ hw hwM,
    fun x hx => ⟨(hSigned x hx).1, (hSigned x hx).2, hn x hx, hM x hx⟩⟩

/-- Ordinary prefix envelopes at a larger degree weight suffice for
signed reconstruction on the same reserve as the marked operators. -/
theorem Item4Pencil.normalReserve_of_wideOrdinary
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout J) {R r B : ℝ} (hr : r < R)
    (hκ : 0 < Qout.κ) (hb : 1 ≤ Qout.ρ) (hbB : Qout.ρ ≤ B)
    (hs : Qout.s = infraredScale D.shell (J + 1))
    (hv : ∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (hDiff : ∀ i, DifferentiableOn ℂ (L.value i) (ball 0 R) ∧
      DifferentiableOn ℂ (L.trim i) (ball 0 R)) :
    let E := Item4EndpointCoordinates D.p Qin J
    let a (x : E) := x.pencil P.activity P.relativeActivity P.ratio
    let u (x : E) := P.history + (a x).history
    let V (x : E) := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g (x : E) := D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let O (k : ℕ) (x : E) := D.item4AddressedOut (V x) (u x) (g x) k
    let s := infraredScale D.shell
    let U₀ (x : E) := D.rootInput (j := 0) (fun i => u x i.val) (D.initialRoots (V x))
    (∀ x ∈ ball (0 : E) R, ∀ i, (L.value i x).val = (P.roots x).term i ∧
      (L.trim i x).val = D.rem (J + 1) ((P.roots x).term i)) →
    (∀ x ∈ ball (0 : E) r,
      (∀ j ≤ J, ‖(u x j).2‖ ≤ 1 / 96 ∧
        ∃ c d : ℝ, Nonempty (JetKernelTreeShellControl (g x j) Qout.κ (s j) c d)) ∧
      (∑' i, wickJoinedNormAt ((U₀ x).term i) Qout.κ Qout.ρ (s 0)) < ⊤) →
    (∀ j ≤ J, ∃ v w : Item4RootIx j → ℝ, (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧ Summable v ∧ Summable w ∧
      ∀ x ∈ ball (0 : E) R, ∀ i, ((O j x).term i).normAt Qout.κ B (s (j + 1)) ≤ ENNReal.ofReal (v i) ∧
        wickJoinedNormAt (D.rem (j + 1) ((O j x).term i)) Qout.κ B (s (j + 1)) ≤ ENNReal.ofReal (w i)) →
    ∀ wM : Item4MarkedIx D J → ℝ, Summable wM →
      (∀ x ∈ ball (0 : E) r, ∀ i,
        (∀ v, (L.marked i x v).val = P.mark x v i ∧
          (L.trimMarked i x v).val = D.rem (J + 1) (P.mark x v i)) ∧
        ‖L.marked i x‖ + ‖L.trimMarked i x‖ ≤ wM i) →
      P.NormalReserve L R r := by
  intro E a u V g O s U₀ hVal hControl hWide wM hwM hM
  obtain ⟨v, w, hn, hv₀, hw₀, hRoot⟩ := hWide J le_rfl
  obtain ⟨e, he, hE⟩ := P.ordinaryValueEnvelope_of_rootBudget R hκ.le hs le_rfl hbB
    L.value L.trim hVal v w hv₀ hw₀ hn hRoot
  apply P.normalReserve_of_signedLifts L hr hDiff hVal e he hE wM hwM hM
  intro x hx
  have hxR := ball_subset_ball hr.le hx
  obtain ⟨hC, hI⟩ := hControl x hx
  apply P.ordinarySums_of_addressedMass x (fun i => L.value i x) (fun i => L.trim i x) hκ hb hs hv
    (fun j hj => (hC j hj).1) hI (fun j hj => (hC j hj).2) _ (hVal x hxR)
  intro j hj
  let t := s (j + 1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨v, w, hn, hv₀, hw₀, hW⟩ := hWide j hj
  constructor
  · refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal (v i)) fun i => ?_).trans_lt ?_
    · exact (item4_normAt_le_of_weights _ le_rfl Qout.rho_pos.le hbB ht).trans (hW x hxR i).1
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hn i).1) hv₀]
      exact ENNReal.ofReal_lt_top
  · refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal (w i)) fun i => ?_).trans_lt ?_
    · exact (item4_joined_mono_reserve _ le_rfl Qout.rho_pos.le hbB ht.le).trans (hW x hxR i).2
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hn i).2) hw₀]
      exact ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG.Packet3
