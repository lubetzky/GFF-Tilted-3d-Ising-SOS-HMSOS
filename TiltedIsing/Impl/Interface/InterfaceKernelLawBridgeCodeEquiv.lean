-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSupportedRecords

/-! # Correspondence from injective group codes

At §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] the chart code retains the group
nesting. Equal images of injective group codes therefore provide the group
correspondence needed by the site-record comparison.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Equal finite images of codes injective on their respective domains give a
code-preserving equivalence of the domains. -/
theorem interfaceKernelLaw_equiv_of_injective_codes {α β γ : Type*}
    (S : Finset α) (T : Finset β) (f : α → γ) (g : β → γ)
    (hf : Set.InjOn f (S : Set α)) (hg : Set.InjOn g (T : Set β))
    (h : S.image f = T.image g) :
    ∃ e : ↥S ≃ ↥T, ∀ x : ↥S, f x.1 = g (e x).1 := by
  have exists_match (x : ↥S) : ∃ y ∈ T, g y = f x.1 := by
    have hx : f x.1 ∈ T.image g := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩
    exact Finset.mem_image.mp hx
  let F : ↥S → ↥T := fun x => ⟨Classical.choose (exists_match x), (Classical.choose_spec (exists_match x)).1⟩
  have hF (x : ↥S) : g (F x).1 = f x.1 := (Classical.choose_spec (exists_match x)).2
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hf x.2 y.2
    rw [← hF x, ← hF y, hxy]
  have hsurj : Function.Surjective F := by
    intro y
    have hy : g y.1 ∈ S.image f := by
      rw [h]
      exact Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    apply hg (F ⟨x, hx⟩).2 y.2
    exact (hF ⟨x, hx⟩).trans he
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun x => (hF x).symm⟩

/-- The anchor-relative code of one complete group, preserving its components. -/
def interfaceKernelLawGroupCode
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (root : Cube)
    (g : Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))) :=
  g.image (fun d => d.image (fun z => (interfaceChartAtomCode ch z).image (· - root)))

/-- Equal nested observation codes identify their group-code images. -/
theorem interfaceKernelLawGroupCode_image_eq_of_observation_eq
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (root root' : Cube)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (G' : Finset (Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))))
    (h : interfaceChartObservationRelative root (interfaceChartObservationCode ch G) =
      interfaceChartObservationRelative root' (interfaceChartObservationCode ch' G')) :
    G.image (interfaceKernelLawGroupCode ch root) =
      G'.image (interfaceKernelLawGroupCode ch' root') := by
  simp only [interfaceChartObservationRelative, interfaceChartObservationCode,
    Finset.image_image, Function.comp_def] at h
  exact h

/-- Matching nested observations produce a code-preserving correspondence of
complete groups whenever the group codes distinguish groups on both sides. -/
theorem interfaceKernelLawGroupEquiv_of_observation_eq_of_injective
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (root root' : Cube)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (G' : Finset (Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))))
    (hinj : Set.InjOn (interfaceKernelLawGroupCode (hφ := hφ) ch root) (↑G : Set (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))))
    (hinj' : Set.InjOn (interfaceKernelLawGroupCode (hφ := hψ) ch' root') (↑G' : Set (Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)))))
    (h : interfaceChartObservationRelative root (interfaceChartObservationCode ch G) =
      interfaceChartObservationRelative root' (interfaceChartObservationCode ch' G')) :
    ∃ e : ↥G ≃ ↥G', ∀ g : ↥G,
      interfaceKernelLawGroupCode ch root g.1 = interfaceKernelLawGroupCode ch' root' (e g).1 := by
  apply interfaceKernelLaw_equiv_of_injective_codes G G' _ _ hinj hinj'
  have hh := interfaceKernelLawGroupCode_image_eq_of_observation_eq ch ch' root root' G G' h
  simpa only [Finset.ext_iff, Finset.mem_image] using hh

/-- Localized atoms make the complete-group code injective on a collection. -/
theorem interfaceKernelLawGroupCode_injOn_of_localized
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (root : Cube)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (hG : ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch) :
    Set.InjOn (interfaceKernelLawGroupCode (hφ := hφ) ch root) (↑G : Set _) := by
  intro g hg g' hg' heq
  have hobs : interfaceChartObservationCode ch {g} = interfaceChartObservationCode ch {g'} := by
    apply interfaceChartObservationRelative_injective root
    simp only [interfaceChartObservationRelative, interfaceChartObservationCode,
      Finset.image_singleton, Finset.image_image, Function.comp_def]
    exact congrArg (fun x : Finset (Finset (Finset Cube)) => ({x} : Finset _)) heq
  have hl : ∀ k ∈ ({g} : Finset _), ∀ d ∈ k, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch := by
    simpa only [Finset.mem_singleton, forall_eq] using hG g hg
  have hl' : ∀ k ∈ ({g'} : Finset _), ∀ d ∈ k, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch := by
    simpa only [Finset.mem_singleton, forall_eq] using hG g' hg'
  have hh := interfaceChartObservationCode_injOn_localized ch hl hl' hobs
  exact Finset.singleton_injective hh

/-- Localized matching observations have a code-preserving group equivalence. -/
theorem interfaceKernelLawGroupEquiv_of_observation_eq_of_localized
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (root root' : Cube)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (G' : Finset (Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))))
    (hG : ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch)
    (hG' : ∀ g ∈ G', ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch')
    (h : interfaceChartObservationRelative root (interfaceChartObservationCode ch G) =
      interfaceChartObservationRelative root' (interfaceChartObservationCode ch' G')) :
    ∃ e : ↥G ≃ ↥G', ∀ g : ↥G,
      interfaceKernelLawGroupCode ch root g.1 = interfaceKernelLawGroupCode ch' root' (e g).1 :=
  interfaceKernelLawGroupEquiv_of_observation_eq_of_injective ch ch' root root' G G'
    (interfaceKernelLawGroupCode_injOn_of_localized ch root G hG)
    (interfaceKernelLawGroupCode_injOn_of_localized ch' root' G' hG') h

/-- Localized supported observations with matching per-group physical data
have the same restricted site law. -/
theorem interfaceKernelLawRealizationLaw_eq_of_localized_group_codes {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q q' : InterfaceKernelLawRealization U β margin A r b)
    (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
    (root root' : Cube)
    (hcode : (interfaceKernelLawRealizationGroups q).map
        (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) =
      (interfaceKernelLawRealizationGroups q').map
        (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch'))
    (hloc : ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
      ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch)
    (hloc' : ∀ G ∈ (interfaceKernelLawRealizationGroups q').support,
      ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch')
    (hrecord : ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
      ∀ G' ∈ (interfaceKernelLawRealizationGroups q').support,
      ∀ g ∈ G, ∀ g' ∈ G',
      interfaceKernelLawGroupCode ch root g = interfaceKernelLawGroupCode ch' root' g' →
      ∀ x ∈ A,
        planarComponent (diagonalLattice q.n q.a q.c)
          (interfaceGroupTriangles (interfaceWitnessEnlargement U β q.M) g) (blackVertex x) =
        planarComponent (diagonalLattice q'.n q'.a q'.c)
          (interfaceGroupTriangles (interfaceWitnessEnlargement U β q'.M) g') (blackVertex x) ∧
        interfaceGroupDatum (interfaceWitnessEnlargement U β q.M) g x =
        interfaceGroupDatum (interfaceWitnessEnlargement U β q'.M) g' x) :
    interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  apply interfaceKernelLawRealizationLaw_eq_of_supported_group_records q q' ch ch' root root' hcode
  intro G hG G' hG' heq
  obtain ⟨e, he⟩ := interfaceKernelLawGroupEquiv_of_observation_eq_of_localized
    ch ch' root root' G G' (hloc G hG) (hloc' G' hG') heq
  refine ⟨e, ?_, ?_⟩
  · intro g x hx
    exact (hrecord G hG G' hG' g.1 g.2 (e g).1 (e g).2 (he g) x hx).1
  · intro g x hx
    exact (hrecord G hG G' hG' g.1 g.2 (e g).1 (e g).2 (he g) x hx).2

end
end TiltedIsing.Impl.Interface
