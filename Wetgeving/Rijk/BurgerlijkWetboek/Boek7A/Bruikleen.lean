import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 7A, titel 13: bruikleen (art. 7A:1777–1790)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>

De omschrijving van art. 7A:1777 staat bij de huur, in `Boek7/HuurEnPacht.lean`, waar ook is bewezen dat huur en bruikleen elkaar uitsluiten.

Open normen ("als een zorgvuldig en redelijk handelend persoon", "dringende en onverwachts opkomende redenen") zijn invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7A:1778: de eigendom blijft bij de uitlener. -/
@[artikel "7A:1778"]
inductive Bruikleenpartij where
  | uitlener
  | gebruiker
  deriving DecidableEq, Repr

/-- Art. 7A:1778. -/
@[artikel "7A:1778"]
def art7A_1778_eigenaar : Bruikleenpartij := .uitlener

/-- Art. 7A:1780: wie na een overlijden de bruikleen voortzet. Aan de kant van de uitlener de erfgenamen, of bij de wettelijke verdeling van art. 4:13 de echtgenoot of geregistreerde partner;
aan de kant van de gebruiker zijn erfgenamen, tenzij om zijn persoon is uitgeleend. -/
@[artikel "7A:1780" 1, artikel "7A:1780" 2]
inductive Rechtsopvolger where
  | erfgenamen
  | echtgenoot
  deriving DecidableEq, Repr

/-- Art. 7A:1780 lid 1: aan de kant van de uitlener. `wettelijkeVerdeling`: de nalatenschap wordt volgens art. 4:13 verdeeld. -/
@[artikel "7A:1780" 1]
def art7A_1780_uitlenerOpgevolgdDoor (relatie : Relatie) (wettelijkeVerdeling : Bool) : Rechtsopvolger :=
  if wettelijkeVerdeling && relatie.echtgenootInBoek4 then .echtgenoot else .erfgenamen

/-- Art. 7A:1780 lid 2: behouden de erfgenamen van de gebruiker het genot? Niet als alleen om zijn persoon is uitgeleend. -/
@[artikel "7A:1780" 2]
def art7A_1780_erfgenamenGebruikerBehouden (omZijnPersoon : Bool) : Bool := !omZijnPersoon

/-- **Ook een van tafel en bed gescheiden echtgenoot is in Boek 4 echtgenoot en neemt de uitlening over bij de wettelijke verdeling**, een ex niet. De erfgenamen van de gebruiker
houden de zaak niet als zij alleen om de persoon is geleend. -/
theorem art7A_1780_opvolging (w : Bool) : art7A_1780_uitlenerOpgevolgdDoor .tafelEnBedGescheiden true = .echtgenoot ∧ art7A_1780_uitlenerOpgevolgdDoor .geeindigd w = .erfgenamen ∧
    art7A_1780_uitlenerOpgevolgdDoor .gehuwd false = .erfgenamen ∧ art7A_1780_erfgenamenGebruikerBehouden true = false := by cases w <;> decide

/-- Art. 7A:1781 lid 2: geoorloofd gebruik is dat wat de aard van de zaak meebrengt of wat is afgesproken. Leeskeuze: een afgesproken gebruik vervangt dat naar de aard. -/
@[artikel "7A:1781" 2]
def art7A_1781_gebruik (volgensAard : Bool) (volgensAfspraak : Option Bool) : Bool := volgensAfspraak.getD volgensAard

/-- Wat er met een geleende zaak misging. -/
@[artikel "7A:1781" 1, artikel "7A:1782", artikel "7A:1783", artikel "7A:1784"]
structure Bruikleenschade where
  /-- De toerekenbaarheid van een tekortkoming in zorg of gebruik (art. 7A:1781, met art. 6:74 en 6:75). -/
  oorzaak : Oorzaak := {}
  /-- Art. 7A:1782: een toeval dat hij had kunnen voorkomen door zijn eigen zaak te gebruiken. -/
  eigenZaakHadGekund : Bool := false
  /-- Art. 7A:1782: hij kon er maar een van beide behouden en koos de zijne. -/
  eigenZaakVoorgetrokken : Bool := false
  /-- Art. 7A:1783: de zaak is bij het uitlenen geschat. -/
  geschat : Bool := false
  /-- Art. 7A:1783: "ten ware het tegendeel mogt bedongen zijn". -/
  anderBedongen : Bool := false
  /-- De zaak ging verloren; anders verminderde zij alleen in waarde. -/
  verloren : Bool := true
  /-- Art. 7A:1784: de vermindering komt alleen door het gebruik waarvoor is geleend. -/
  alleenDoorGebruik : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7A:1781–1784: is de gebruiker aansprakelijk? Slijtage door het afgesproken gebruik zonder zijn schuld nooit (1784). Verder als het hem is toe te rekenen, en bij verlies ook
bij toeval dat hij had kunnen voorkomen (1782) of als de zaak is geschat (1783). Art. 7A:1783 noemt alleen verlies. -/
@[artikel "7A:1781" 1, artikel "7A:1782", artikel "7A:1783", artikel "7A:1784"]
def art7A_bruikleen_aansprakelijk (s : Bruikleenschade) : Bool :=
  if !s.verloren && s.alleenDoorGebruik && !s.oorzaak.schuld then false
  else s.oorzaak.toerekenbaar || (s.verloren && (s.eigenZaakHadGekund || s.eigenZaakVoorgetrokken || (s.geschat && !s.anderBedongen)))

/-- **Een geschatte zaak staat voor risico van de lener, ook bij brand zonder zijn schuld**; een ongeschatte niet. Wie bij brand eerst zijn eigen spullen redt, betaalt ook. Slijtage niet. -/
theorem art7A_bruikleen_toeval : let a := art7A_bruikleen_aansprakelijk
    a {} = false ∧ a { geschat := true } = true ∧ a { geschat := true, anderBedongen := true } = false ∧ a { geschat := true, verloren := false } = false ∧
    a { eigenZaakVoorgetrokken := true } = true ∧ a { eigenZaakHadGekund := true } = true ∧ a { oorzaak := { schuld := true } } = true ∧
    a { verloren := false, alleenDoorGebruik := true, oorzaak := { krachtensWet := true } } = false ∧ a { verloren := false, alleenDoorGebruik := true, oorzaak := { schuld := true } } = true := by decide

/-- Art. 7A:1785 en 1789: moet de uitlener kosten vergoeden? Gewone kosten om de zaak te kunnen gebruiken nooit; buitengewone, noodzakelijke kosten tot behoud wel, als zij zo dringend
waren dat hij niet eerst kon waarschuwen. -/
@[artikel "7A:1785", artikel "7A:1789"]
def art7A_1789_vergoeding (tenBehoeveVanGebruik buitengewoonNoodzakelijkTotBehoud teDringendOmTeMelden : Bool) : Bool :=
  !tenBehoeveVanGebruik && buitengewoonNoodzakelijkTotBehoud && teDringendOmTeMelden

/-- **Benzine voor de geleende auto betaalt de lener zelf; een noodreparatie die niet kon wachten, de uitlener.** -/
theorem art7A_1789_noodkosten (b d : Bool) : art7A_1789_vergoeding true b d = false ∧ art7A_1789_vergoeding false true true = true ∧ art7A_1789_vergoeding false true false = false := by
  cases b <;> cases d <;> decide

/-- Art. 7A:1786: wie samen lenen, zijn hoofdelijk verbonden tot teruggave. -/
@[artikel "7A:1786"]
def art7A_1786_teruggave : VerdelingAansprakelijkheid := art6_6_verdeling false (some .hoofdelijk) none false

/-- Art. 7A:1786: de schade door niet of slecht teruggeven vordert de uitlener van ieder voor het geheel, tenzij de tekortkoming aan geen van hen kan worden toegerekend. -/
@[artikel "7A:1786"]
def art7A_1786_schadeHoofdelijk (oorzaken : List Oorzaak) : Bool := oorzaken.any (·.toerekenbaar)

/-- **De schuld van één lener maakt alle leners aansprakelijk**; is het niemand te verwijten, dan geen. -/
theorem art7A_1786_eenVoorAllen (s : Nat) : art7A_1786_schadeHoofdelijk [{}, { schuld := true }] = true ∧ art7A_1786_schadeHoofdelijk [{}, {}] = false ∧ art7A_1786_teruggave.teVorderen s 2 = (s, 1) := by
  refine ⟨by decide, by decide, rfl⟩

/-- Art. 7A:1787 en 1788: kan de uitlener de zaak terugvorderen? Na de bepaalde tijd, of zonder bepaalde tijd als zij tot het gebruik heeft gediend of kunnen dienen. Eerder alleen als
de rechter de gebruiker daartoe noodzaakt, wegens dringende en onverwachte eigen behoefte. -/
@[artikel "7A:1787", artikel "7A:1788"]
def art7A_1787_terugvorderbaar (bepaaldeTijdVerstreken : Option Bool) (gebruikKonDienen rechterNoodzaakt : Bool) : Bool :=
  bepaaldeTijdVerstreken.getD gebruikKonDienen || rechterNoodzaakt

/-- **Is een tijd afgesproken, dan helpt het niet dat de lener al klaar is**; de rechter kan de uitlener wel eerder helpen. -/
theorem art7A_1787_tijd : art7A_1787_terugvorderbaar (some false) true false = false ∧ art7A_1787_terugvorderbaar (some false) false true = true ∧
    art7A_1787_terugvorderbaar none true false = true ∧ art7A_1787_terugvorderbaar (some true) false false = true := by decide

/-- Art. 7A:1790: de uitlener staat in voor nadeel door gebreken die hij kende en niet noemde. -/
@[artikel "7A:1790"]
def art7A_1790_uitlenerAansprakelijk (gebrekKanSchaden uitlenerKende gemeld : Bool) : Bool := gebrekKanSchaden && uitlenerKende && !gemeld

/-- **Wie een gebrek niet kende, hoeft er niet voor te betalen**, anders dan een verhuurder. -/
theorem art7A_1790_onbekend (g m : Bool) : art7A_1790_uitlenerAansprakelijk g false m = false ∧ art7A_1790_uitlenerAansprakelijk true true false = true ∧ art7A_1790_uitlenerAansprakelijk true true true = false := by
  cases g <;> cases m <;> decide

/-- **Wie goed gebruikt en toch iets kwijtraakt door diefstal zonder verwijt, is niet aansprakelijk; ander gebruik dan afgesproken is wel een tekortkoming.** -/
theorem art7A_1781_anderGebruik : art7A_1781_gebruik true (some false) = false ∧ art7A_1781_gebruik false (some true) = true ∧ art7A_1781_gebruik true none = true ∧
    art7A_1778_eigenaar = .uitlener := by decide

end Wetgeving.BurgerlijkWetboek
