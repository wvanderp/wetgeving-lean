import Wetgeving.Rijk.FinancieleVerhoudingswet.H02.SpecifiekeUitkeringen
import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.Opvangtaak
import Wetgeving.Rijk.WetCentraalOrgaanOpvangAsielzoekers.H01.Opvangtaak
import Wetgeving.Rijk.WetStructuurUitvoeringsorganisatieWerkEnInkomen.H05.Polisadministratie

/-!
# Tijdelijke wet opvang ontheemden Oekraïne: nadere regels, geld, gegevens en andere wetten (art. 3–9)

Bron: BWBR0049876, toestand 2025-07-01; art. 8 en 9 uit Stb. 2024, 190, omdat het Basiswettenbestand hun tekst niet toont.
-/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

/-! ## Art. 3 en 5: ministeriële regelingen -/

/-- De onderwerpen waarover bij ministeriële regeling regels komen. -/
@[artikel "3", artikel "4", artikel "6" 4]
inductive Onderwerp where
  /-- Art. 3 lid 1: de verstrekkingen aan ontheemden. -/
  | verstrekkingen
  /-- Art. 3 lid 1: de voorwaarden waaronder zij die krijgen. -/
  | voorwaarden
  /-- Art. 3 lid 2: de verplichte eigen bijdrage. -/
  | eigenBijdrage
  /-- Art. 3 lid 2, slot: geen toelage meer bij voldoende inkomsten uit arbeid. -/
  | eindeToelage
  /-- Art. 3 lid 3: hoe de minister voor de medische zorg zorgt. -/
  | medischeZorg
  /-- Art. 4: de specifieke uitkering aan gemeenten. -/
  | uitkeringGemeenten
  /-- Art. 6 lid 4: waarborgen bij gegevens over gezondheid. -/
  | waarborgenGezondheid
  deriving DecidableEq, Repr

/-- Het artikel waarop regels over dit onderwerp berusten. -/
@[artikel "3", artikel "4", artikel "6" 4]
def Onderwerp.grondslag : Onderwerp → String
  | .uitkeringGemeenten => "4"
  | .waarborgenGezondheid => "6"
  | _ => "3"

/-- De minister moet deze regels stellen; alleen bij de medische zorg "kunnen" zij worden gesteld. -/
@[artikel "3" 1, artikel "3" 2, artikel "3" 3, artikel "4", artikel "6" 4]
def regelsVerplicht : Onderwerp → Bool
  | .medischeZorg => false
  | _ => true

/-- Art. 3 lid 2: een eigen bijdrage van dit bedrag mag. "Slechts verschuldigd indien de ontheemde inkomsten uit arbeid heeft" en "ten hoogste de
economische waarde van de aan de ontheemde geboden verstrekkingen". Bedragen in eurocent per maand. -/
@[artikel "3" 2]
def art3_lid2_bijdrageToegestaan (inkomstenUitArbeid : Bool) (waarde bedrag : Nat) : Bool :=
  decide (bedrag = 0) || (inkomstenUitArbeid && decide (bedrag ≤ waarde))

/-- **Zonder inkomsten uit arbeid is de bijdrage nul**, en met zulke inkomsten nooit meer dan de waarde van wat iemand krijgt. -/
theorem art3_lid2_grens (a : Bool) (w b : Nat) :
    art3_lid2_bijdrageToegestaan a w b = true ↔ b = 0 ∨ (a = true ∧ b ≤ w) := by simp [art3_lid2_bijdrageToegestaan]

/-- Alleen over de medische zorg mag de minister zwijgen. -/
theorem regelsVerplicht_behalveZorg (o : Onderwerp) : regelsVerplicht o = false ↔ o = .medischeZorg := by cases o <;> decide

/-- De twee regelingen die er al waren toen deze wet in werking trad. -/
@[artikel "5"]
inductive OudeRegeling where
  | opvang | bekostiging
  deriving DecidableEq, Repr

/-- Art. 5: waarop zij sindsdien berusten, als artikel van deze wet. -/
@[artikel "5" 1, artikel "5" 2]
def art5_berustOp : OudeRegeling → String
  | .opvang => "3"
  | .bekostiging => "4"

/-! ## Art. 4: de specifieke uitkering -/

/-- Art. 4: de uitkering aan gemeenten voor de kosten van de opvang. -/
@[artikel "4"]
def art4_uitkering : FinancieleVerhoudingswet.Bijdrage := { uitRijksKas := true, onderVoorwaarden := true, bepaaldOpenbaarBelang := true }

/-- Art. 4 is de grondslag in een wet die art. 17 lid 1 Financiële-verhoudingswet verlangt. -/
@[artikel "4"]
def art4_regelwijze : FinancieleVerhoudingswet.Regelwijze := .krachtensWet

/-- **Dankzij art. 4 kan de minister gemeenten jaar na jaar betalen.** Zonder die grondslag had een ministeriële regeling alleen gekund voor een
eenmalige uitkering of in een geval van art. 4:23 lid 3 Awb, zoals vooruitlopend op een wet. -/
theorem art4_grondslagNodig (a : FinancieleVerhoudingswet.Aard) (nu : Dag) (h : a.eenmalig = false) (h2 : a.geval = .geen) :
    FinancieleVerhoudingswet.art15a_specifiekeUitkering art4_uitkering = true ∧
    FinancieleVerhoudingswet.art17_magZo a nu art4_regelwijze = true ∧
    FinancieleVerhoudingswet.art17_magZo a nu .ministerieleRegeling = false := by
  refine ⟨by decide, rfl, ?_⟩
  simp [FinancieleVerhoudingswet.art17_magZo, FinancieleVerhoudingswet.Aard.inAfwachting, FinancieleVerhoudingswet.Aard.zonderVoorschrift, h, h2]

/-! ## Art. 6 en 7: persoonsgegevens -/

/-- Art. 6 lid 1 en 2: het orgaan mag voor dit onderdeel gegevens over gezondheid verwerken, als dat noodzakelijk is voor zijn eigen taak. -/
@[artikel "6" 1, artikel "6" 2]
def art6_magGezondheidVerwerken (o : Orgaan) (voor : Zorgonderdeel) (noodzakelijk : Bool) : Bool :=
  noodzakelijk && art2_draagtZorg voor == o

/-- Art. 6 lid 3: uiterlijk binnen vier jaar na de eerste verwerking worden de gegevens verwijderd. -/
@[artikel "6" 3]
def art6_lid3_uiterlijk (eersteVerwerking : Dag) : Dag := Kalender.jarenLater eersteVerwerking 4

/-- Art. 6 lid 3: het gegeven mag op dag `d` nog worden bewaard. -/
@[artikel "6" 3]
def art6_lid3_magBewaren (eersteVerwerking d : Dag) (noodzakelijk : Bool) : Bool :=
  noodzakelijk && decide (d ≤ art6_lid3_uiterlijk eersteVerwerking)

/-- **De gemeente mag geen gezondheidsgegevens verwerken voor de medische zorg**, want die is de taak van de minister. Het omgekeerde geldt voor de
opvang. -/
theorem art6_iederZijnTaak (o : Orgaan) (z : Zorgonderdeel) :
    art6_magGezondheidVerwerken o z true = true ↔ art2_draagtZorg z = o := by simp [art6_magGezondheidVerwerken]

theorem art6_gemeenteNietVoorZorg (n : Bool) :
    art6_magGezondheidVerwerken .college .kostenMedischeZorg n = false ∧
    art6_magGezondheidVerwerken .college .beschikbaarheidMedischeZorg n = false ∧
    art6_magGezondheidVerwerken .college .immaterieleOpvang n = n ∧ art6_magGezondheidVerwerken .minister .materieleOpvang n = false := by
  cases n <;> decide

/-- Een gegeven van 1 maart 2024 moet uiterlijk op 1 maart 2028 weg zijn, ook als het nog nodig is. -/
theorem art6_lid3_vierJaar :
    art6_lid3_magBewaren (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2028, 3, 1⟩) true = true ∧
    art6_lid3_magBewaren (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2028, 3, 2⟩) true = false ∧
    art6_lid3_magBewaren (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2024, 3, 1⟩) false = false := by decide +kernel

/-- Art. 7: het UWV verstrekt het college de gegevens van art. 33 lid 2 onder a tot en met d Wet SUWI, voor zover noodzakelijk voor de opvang. -/
@[artikel "7"]
def art7_uwvVerstrekt (g : WetStructuurUitvoeringsorganisatieWerkEnInkomen.Polisgegeven) (noodzakelijk : Bool) : Bool :=
  noodzakelijk && g != .e_statistiek

/-- **Art. 7 voegt precies de loongegevens van de Belastingdienst toe** aan wat het UWV op grond van art. 33 lid 9 Wet SUWI al aan bestuursorganen
verstrekt. Daarvoor is het UWV alleen verwerker; daarom regelt de tweede zin van art. 7 dat de Belastingdienst ze mede voor deze taak levert. -/
theorem art7_voegtLoongegevensToe (g : WetStructuurUitvoeringsorganisatieWerkEnInkomen.Polisgegeven) :
    (art7_uwvVerstrekt g true = true ∧ WetStructuurUitvoeringsorganisatieWerkEnInkomen.art33_lid9_verstrekt g = false) ↔ g = .d_loonbelasting := by
  cases g <;> decide

/-- Wat niet nodig is voor de opvang, verstrekt het UWV niet; statistische gegevens nooit. -/
theorem art7_grenzen (g : WetStructuurUitvoeringsorganisatieWerkEnInkomen.Polisgegeven) (n : Bool) :
    art7_uwvVerstrekt g false = false ∧ art7_uwvVerstrekt .e_statistiek n = false := by cases g <;> cases n <;> decide

/-! ## Art. 8 en 9: de Wet Centraal Orgaan opvang asielzoekers -/

/-- Art. 8 onder A met art. 9: onder welke letter "ontheemde" in art. 1 van de Wet COA kwam te staan. `eerder`: de wet over de gemeentelijke taak voor
asielopvang (Kamerstuk 36 333) wijzigde dat artikel eerder dan deze wet. -/
@[artikel "8", artikel "9"]
def art9_letterOntheemde (eerder : Bool) : String := if eerder then "f" else "e"

/-- **De Wet COA ziet eruit zoals art. 9 onder 1 voorspelt**: de wet over de gemeentelijke taak was eerder, en "ontheemde" staat onder f. -/
theorem art9_uitkomstInWetCoa :
    (art9_letterOntheemde true, "ontheemde") ∈ WetCentraalOrgaanOpvangAsielzoekers.art1_begrippen ∧
    (art9_letterOntheemde false, "ontheemde") ∉ WetCentraalOrgaanOpvangAsielzoekers.art1_begrippen := by decide

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
