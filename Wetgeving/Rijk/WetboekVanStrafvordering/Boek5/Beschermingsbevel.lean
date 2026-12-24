import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Leeftijdsgrens
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wetboek van Strafvordering, Boek 5, titel 8: het Europees beschermingsbevel (art. 5.8.1–5.8.17)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Een jaar is 365 dagen.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Verboden die een beschermingsbevel kan bevatten (art. 5.8.1 en 5.8.3 onder a, herhaald in art. 5.8.6 lid 1). -/
@[artikel "5.8.1", artikel "5.8.3", artikel "5.8.6" 1]
inductive Beschermingsverbod where
  | locatieverbod
  | contactverbod
  | afstandsverbod
  deriving DecidableEq, Repr

/-- Een beschermingsbevel uit een andere lidstaat (art. 5.8.3 en 5.8.5). -/
@[artikel "5.8.3", artikel "5.8.5" 1]
structure Beschermingsbevel where
  verboden : List Beschermingsverbod
  /-- a en b: het formulier is volledig, zo nodig na aanvulling. -/ volledig : Bool := true
  /-- c -/ strafbaarInNederland : Bool := true
  /-- d -/ onschendbaar : Bool := false
  /-- e -/ verjaardMetRechtsmacht : Bool := false
  /-- f -/ neBisInIdem : Bool := false
  /-- g -/ leeftijdBijFeit : Nat
  /-- h -/ grotendeelsInNederland : Bool := false
  /-- De duur van de buitenlandse maatregel in dagen. -/ duur : Nat
  deriving DecidableEq, Repr

/-- Art. 5.8.3: is het bevel vatbaar voor erkenning? -/
@[artikel "5.8.3"]
def Beschermingsbevel.vatbaar (b : Beschermingsbevel) : Bool := !b.verboden.isEmpty && b.volledig

/-- Art. 5.8.5 lid 1: *kan* de officier weigeren? -/
@[artikel "5.8.5" 1]
def Beschermingsbevel.magWeigeren (b : Beschermingsbevel) : Bool :=
  !b.vatbaar || !b.strafbaarInNederland || b.onschendbaar || b.verjaardMetRechtsmacht || b.neBisInIdem || !art486_vervolgbaar b.leeftijdBijFeit ||
    b.grotendeelsInNederland

/-- Art. 5.8.5 lid 2: bij weigering hoort het slachtoffer dat een Nederlandse maatregel mogelijk is. -/
@[artikel "5.8.5" 2]
def art5_8_5_slachtofferInlichten (geweigerd : Bool) : Bool := geweigerd

/-- Art. 5.8.4 lid 1–3, 6 en 7: de officier erkent binnen achtentwintig dagen; art. 5.8.4 lid 4 en 5: hoogstens achtentwintig dagen om aan te vullen of te
vertalen. Hier begint de termijn na een aanvulling opnieuw. -/
@[artikel "5.8.4" 1, artikel "5.8.4" 2, artikel "5.8.4" 3, artikel "5.8.4" 4, artikel "5.8.4" 5, artikel "5.8.4" 6, artikel "5.8.4" 7]
def art5_8_4_erkennenTot (ontvangst : Dag) (aanvullingNodig : Bool) : Dag := ontvangst + (if aanvullingNodig then 28 else 0) + 28

/-- Art. 5.8.6 lid 5: tenuitvoerlegging twee weken na de mededeling. -/
@[artikel "5.8.6" 5]
def art5_8_6_ingang (mededeling : Dag) : Dag := mededeling + 14

/-- **Een slachtoffer dat naar Nederland verhuist, kan zes weken zonder bescherming zijn**, en tien weken als er iets ontbreekt: achtentwintig dagen voor de
erkenning en nog eens twee weken voordat het verbod wordt uitgevoerd. Een voorlopige maatregel kent de titel niet. -/
theorem art5_8_6_gat (o : Nat) : art5_8_6_ingang (art5_8_4_erkennenTot o false) = (o + 42 : Nat) ∧
    art5_8_6_ingang (art5_8_4_erkennenTot o true) = (o + 70 : Nat) := ⟨rfl, rfl⟩

/-- Art. 5.8.6 lid 2–4 en 5.8.8 lid 1: de Nederlandse maatregel duurt zolang de buitenlandse, met verlengingen samen hoogstens een jaar. -/
@[artikel "5.8.6" 2, artikel "5.8.6" 3, artikel "5.8.6" 4, artikel "5.8.8" 1]
def Beschermingsbevel.duurHier (b : Beschermingsbevel) (verlengingen : List Nat := []) : Nat := min (b.duur + verlengingen.sum) 365

/-- **Een contactverbod van vijf jaar uit Frankrijk is hier na een jaar uitgewerkt**, ook als het daar wordt verlengd. Het slachtoffer moet dan een nieuw
bevel laten uitvaardigen of een Nederlandse maatregel vragen. -/
theorem Beschermingsbevel.hoogstensEenJaar (b : Beschermingsbevel) (vs : List Nat) : b.duurHier vs ≤ 365 := Nat.min_le_right _ _

/-- Art. 5.8.6 lid 6: het adres van het slachtoffer blijft geheim, tenzij het voor de uitvoering nodig is. -/
@[artikel "5.8.6" 6]
def art5_8_6_adresGeven (nodigVoorUitvoering : Bool) : Bool := nodigVoorUitvoering

/-- Art. 5.8.7: bij een (dreigende) overtreding mag de politie bevelen de maatregel na te leven; de officier meldt elke overtreding aan de andere staat. -/
@[artikel "5.8.7" 1, artikel "5.8.7" 2, artikel "5.8.7" 3, artikel "5.8.7" 4]
def art5_8_7_bevel (overtreding dreigt : Bool) : Bool := overtreding || dreigt

/-- Art. 5.8.8 lid 2–4 en 5.8.9: wanneer de Nederlandse maatregel wordt ingetrokken: verplicht als het bevel is ingetrokken; anders kan het bij vertrek van
het slachtoffer, na de maximale duur, bij een wijziging die niet past, of bij overdracht van een vonnis of toezichtbeslissing. -/
@[artikel "5.8.8" 2, artikel "5.8.8" 3, artikel "5.8.8" 4, artikel "5.8.9" 1, artikel "5.8.9" 2, artikel "5.8.9" 3]
def art5_8_9_magIntrekken (bevelIngetrokken slachtofferVertrokken duurVerstreken wijzigingPastNiet vonnisOvergedragen : Bool) : Bool :=
  bevelIngetrokken || slachtofferVertrokken || duurVerstreken || wijzigingPastNiet || vonnisOvergedragen

/-! ## Een Nederlands beschermingsbevel (art. 5.8.10–5.8.17) -/

/-- Art. 5.8.10 en 5.8.11: op verzoek van het slachtoffer of zijn vertegenwoordiger, als hier in een strafzaak een van de verboden is opgelegd en het
slachtoffer in een andere lidstaat gaat wonen of verblijven. -/
@[artikel "5.8.10" 1, artikel "5.8.10" 2, artikel "5.8.10" 3, artikel "5.8.11" 1, artikel "5.8.11" 2, artikel "5.8.11" 3]
def art5_8_11_uitvaardigen (opVerzoek strafrechtelijkeMaatregel gaatNaarLidstaat : Bool) (verboden : List Beschermingsverbod) : Bool :=
  opVerzoek && strafrechtelijkeMaatregel && gaatNaarLidstaat && !verboden.isEmpty

/-- Art. 5.8.12: de ander wordt gehoord als dat in de Nederlandse procedure nog niet kon; anders mag het. -/
@[artikel "5.8.12" 1, artikel "5.8.12" 2, artikel "5.8.12" 3, artikel "5.8.12" 4]
def art5_8_12_horenVerplicht (eerderHoorrecht : Bool) : Bool := !eerderHoorrecht

/-- Art. 5.8.2 en 5.8.13–5.8.15: gemotiveerd bericht aan beiden, op het standaardformulier en vertaald toegezonden; en het slachtoffer hoort bij elke
beschermingsmaatregel dat dit bevel bestaat. -/
@[artikel "5.8.2" 1, artikel "5.8.2" 2, artikel "5.8.2" 3, artikel "5.8.13" 1, artikel "5.8.13" 2, artikel "5.8.14" 1, artikel "5.8.14" 2,
  artikel "5.8.14" 3, artikel "5.8.14" 4, artikel "5.8.15"]
def art5_8_15_wijzen (maatregelVoorSlachtoffer : List Beschermingsverbod) : Bool := !maatregelVoorSlachtoffer.isEmpty

/-- Art. 5.8.16 en 5.8.17: wijzigt of vervalt de Nederlandse maatregel, dan kan het bevel mee veranderen, tenzij de andere staat al over de maatregel gaat. -/
@[artikel "5.8.16" 1, artikel "5.8.16" 2, artikel "5.8.16" 3, artikel "5.8.16" 4, artikel "5.8.17"]
def art5_8_16_wijzigbaar (nederlandseMaatregelGewijzigd andereStaatBevoegd : Bool) : Bool := nederlandseMaatregelGewijzigd && !andereStaatBevoegd

end Wetgeving.WetboekVanStrafvordering
