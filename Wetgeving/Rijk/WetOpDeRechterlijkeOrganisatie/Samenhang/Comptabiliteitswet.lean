import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Financien
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Rechtshandelingen
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Verantwoordelijkheden
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bekostiging
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Instemming

/-!
# Het geld van de rechtspraak en de Comptabiliteitswet 2016

De rechtspraak is geen college van de Comptabiliteitswet en heeft geen eigen begroting. De Wet op de rechterlijke organisatie vult dat gat gedeeltelijk.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- **De Tweede Kamer staat sterker dan de rechter als zij om geld vraagt.** Van haar raming kan de minister alleen afwijken om een evident zwaarwegende reden. Voor het voorstel van de Raad voor de rechtspraak volstaan overwegende bezwaren na overleg. Dat geld komt in de departementale begroting; de Kamer heeft een eigen. -/
theorem raming_kamerSterker (r w : Nat) (h : r ≠ w) : (Begrotingsonderdeel.mk r w true true none true).inBegroting = w ∧ (Begrotingsonderdeel.mk r w true false none true).inBegroting = r ∧ (Comptabiliteitswet2016.Kamerraming.mk r w false).inVoorstel = r ∧ (Begrotingsonderdeel.mk r w true true none true).inBegroting ≠ (Comptabiliteitswet2016.Kamerraming.mk r w false).inVoorstel ∧
    Comptabiliteitswet2016.Rijksonderdeel.rechtspraak.begroting = .departementaal ∧ (Comptabiliteitswet2016.Rijksonderdeel.college .statenGeneraal).begroting = .college .statenGeneraal := by
  have h' : ¬ w = r := fun e => h e.symm
  simp [Begrotingsonderdeel.inBegroting, Comptabiliteitswet2016.Kamerraming.inVoorstel, Comptabiliteitswet2016.Rijksonderdeel.begroting, h']

/-- **Zonder eigen regel zou de minister het contract van de rechtbank tekenen.** Art. 35a en 104a wijken af van art. 4.6 lid 1 Comptabiliteitswet; valt de handeling buiten het deel dat de rechtspraak zelf beheert, dan geldt de gewone regel. Wijst een wet een andere minister aan, dan gaat die in beide wetten voor. -/
theorem contract_afwijking (l : Begrotingslaag) (b : Bool) : (namensDeStaat l false false = .minister ∧ Comptabiliteitswet2016.handeltNamensStaat .rechtspraak false = .minister) ∧ namensDeStaat l true false ≠ .minister ∧ namensDeStaat l b true = .andereMinister ∧ Comptabiliteitswet2016.handeltNamensStaat .rechtspraak true = .andereMinister := by
  cases l <;> cases b <;> decide

/-- Het toezicht van Financiën (art. 4.12 lid 1 en 4 Comptabiliteitswet) geldt ook voor de rechtspraak, het voorafgaande toezicht van lid 2 niet: dat Financiën een contract van een rechtbank vooraf moet goedkeuren, kan niet. -/
theorem toezichtFinancien_rechtspraak : overeenkomstigVanToepassing.contains "art. 4.12 lid 1 Comptabiliteitswet 2016" = true ∧ overeenkomstigVanToepassing.contains "art. 4.12 lid 4 Comptabiliteitswet 2016" = true ∧ overeenkomstigVanToepassing.contains "art. 4.12 lid 2 Comptabiliteitswet 2016" = false ∧
    Comptabiliteitswet2016.moetBezwaarMaken [.uitToezicht] = true ∧ Comptabiliteitswet2016.magAangaan true false = false := by decide +kernel

/-- **Een gerecht kan bij spoed betalen zonder toestemming vooraf, een ministerie onder voorafgaand toezicht niet.** Het gerecht meldt het dan meteen aan de Raad (art. 32 lid 5); art. 4.12 lid 2 Comptabiliteitswet kent geen spoed. Zonder spoed, instemming of vrijgegeven post kan het gerecht ook niets. -/
theorem spoeduitgave_verschil (b : Bool) : ({ begrotingHeeftInstemming := false, dringendeSpoed := true } : Gerechtsuitgave).toegestaan = true ∧ ({ begrotingHeeftInstemming := b, dringendeSpoed := true } : Gerechtsuitgave).meldenAanRaad = !b ∧ ({ begrotingHeeftInstemming := false } : Gerechtsuitgave).toegestaan = false ∧
    ({ begrotingHeeftInstemming := false, vrijgegevenPost := true } : Gerechtsuitgave).toegestaan = true ∧ ({ begrotingHeeftInstemming := false, instemmingVoorDezeUitgave := true } : Gerechtsuitgave).toegestaan = true ∧ Comptabiliteitswet2016.magAangaan true false = false := by cases b <;> decide

/-- **De Raad heeft een accountant nodig, een gerecht niet.** Bij de Raad moet ook de minister de controle kunnen inzien. -/
theorem verslag_accountant (a : Option BurgerlijkWetboek.Controleur) (i f : Bool) : (Verslag.mk true true true a i f).volledig .gerecht = true ∧ (Verslag.mk true true true a i f).volledig .raad = (a.any (·.bevoegd) && i && f) ∧ (Verslag.mk true true false (some .registeraccountant) true true).volledig .gerecht = false ∧
    (Verslag.mk true true true (some .ander) true true).volledig .raad = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases i <;> cases f <;> simp [Verslag.volledig]

end Wetgeving.WetOpDeRechterlijkeOrganisatie
