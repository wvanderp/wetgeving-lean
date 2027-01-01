import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurOpzeggingsgronden

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: het einde van de huur van woonruimte (art. 7:271–7:273 en 7:275–7:282)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Opzeggen door de verhuurder is een verzoek: stemt de huurder niet toe, dan loopt de huur door tot de rechter beslist. De gronden staan in `HuurOpzeggingsgronden.lean`. Een einddag is de laatste dag van de huur. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Tijdelijke huur (art. 7:271 lid 1, 2 en 9) -/

/-- Een huur van woonruimte voor bepaalde tijd (art. 7:271 lid 1 en 2). -/
@[artikel "7:271" 1, artikel "7:271" 2]
structure Tijdelijkehuur where
  begin_ : Dag
  /-- De laatste dag van de afgesproken tijd. -/
  einde : Dag
  /-- Lid 2: de huurder hoort bij een categorie uit de algemene maatregel van bestuur (nog niet in Lean). -/
  categorie : Bool := false
  /-- De dag waarop de verhuurder schriftelijk liet weten wanneer de huur verstrijkt. -/
  aangekondigd : Option Dag := none
  /-- Aansluitend is met dezelfde huurder een nieuwe huur gesloten. -/
  opvolgend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:271 lid 2: is dit een echt tijdelijke huur: voor een aangewezen categorie en voor twee jaar of korter? -/
@[artikel "7:271" 2]
def Tijdelijkehuur.echtTijdelijk (t : Tijdelijkehuur) : Bool := t.categorie && decide (t.einde < naMaandenVanaf t.begin_ 24)

/-- Art. 7:271 lid 2: kwam de aankondiging op tijd: niet eerder dan drie maanden en uiterlijk een maand voor de afloop? Leeskeuze: "niet eerder dan drie maanden" is geteld zoals bij art. 7:274 lid 7 onder b en 7:277 lid 2 (`termijnEindeMaanden`), en "uiterlijk een maand" van datum tot datum, zoals een opzegtermijn.
Andere lezing: ook de drie maanden van datum tot datum tellen, vooruit vanaf de brief; dan eindigen zij na een brief van 30 september op 30 december, en is die brief te vroeg bij een afloop op 31 december. -/
@[artikel "7:271" 2]
def Tijdelijkehuur.opTijdAangekondigd (t : Tijdelijkehuur) : Bool := t.aangekondigd.any fun a => decide (t.einde ≤ termijnEindeMaanden a 3) && decide (maandenLater a 1 ≤ t.einde)

/-- Art. 7:271 lid 1 en 2: wat er na de afgesproken tijd gebeurt. Alleen een echt tijdelijke huur met een tijdige aankondiging loopt af; elke andere loopt door. -/
@[artikel "7:271" 1, artikel "7:271" 2]
def Tijdelijkehuur.duur (t : Tijdelijkehuur) : Huurduur := if t.echtTijdelijk && t.opTijdAangekondigd && !t.opvolgend then .bepaald t.einde else .onbepaald

/-- **Een contract voor een jaar stopt niet vanzelf**, behalve voor aangewezen groepen zoals studenten van ver, en dan alleen als de verhuurder op tijd schrijft. Afgelopen op 31 december 2026: de brief moet tussen 30 september en 30 november komen. -/
theorem art7_271_jaarcontract : let t : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 12, 31⟩, categorie := true, aangekondigd := some (Datum.nr ⟨2026, 11, 30⟩) }
    t.duur = .bepaald t.einde ∧ Tijdelijkehuur.duur { t with categorie := false } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := none } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 12, 1⟩) } = .onbepaald ∧
    Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 9, 29⟩) } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 9, 30⟩) } = .bepaald t.einde ∧ Tijdelijkehuur.duur { t with opvolgend := true } = .onbepaald ∧
    Tijdelijkehuur.echtTijdelijk { t with einde := Datum.nr ⟨2027, 12, 31⟩ } = true ∧ Tijdelijkehuur.echtTijdelijk { t with einde := Datum.nr ⟨2028, 1, 1⟩ } = false := by decide +kernel

/-- **Twee jaar vanaf 29 februari 2024 lopen tot en met 28 februari 2026**; één dag langer is te lang voor een echt tijdelijke huur (art. 7:271 lid 2). -/
theorem art7_271_lid2_schrikkeldag : let t (tot : Dag) : Tijdelijkehuur := { begin_ := Datum.nr ⟨2024, 2, 29⟩, einde := tot, categorie := true }; let f := Datum.nr ⟨2026, 2, 28⟩
    (t f).echtTijdelijk = true ∧ (t (f + 1)).echtTijdelijk = false := by decide +kernel

/-- Een Kamer over het ontwerp van de maatregel (art. 7:271 lid 9). -/
@[artikel "7:271" 9]
structure Kamerwens where
  /-- Door of namens de Kamer. -/
  doorKamer : Bool := false
  /-- Het aantal leden dat de wens uitspreekt, en het grondwettelijk aantal leden (art. 51 Grondwet). -/
  leden : Nat := 0
  grondwettelijkAantal : Nat
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 7:271 lid 9: komt deze wens op tijd, uit een Kamer of van ten minste een vijfde van haar leden? `overgelegd`: de dag van de overlegging aan beide Kamers. "Binnen die termijn" is naar de letter niet vóór de overlegging. Andere lezing, naar de strekking: een wens van eerder die niet is ingetrokken, telt ook. -/
@[artikel "7:271" 9]
def Kamerwens.telt (w : Kamerwens) (overgelegd : Dag) : Bool := decide (overgelegd ≤ w.op) && decide (w.op ≤ huurtermijnEinde overgelegd (.weken 4)) && (w.doorKamer || decide (w.grondwettelijkAantal ≤ 5 * w.leden))

/-- Art. 7:271 lid 9: kan de maatregel over de categorieën op dag `d` worden voorgedragen? Vier weken na de overlegging aan beide Kamers, tenzij een Kamer of een vijfde van haar leden intussen een wet wil. -/
@[artikel "7:271" 9]
def art7_271_voordracht (overgelegd : Dag) (wensen : List Kamerwens) (d : Dag) : Bool :=
  decide (huurtermijnEinde overgelegd (.weken 4) < d) && !wensen.any (·.telt overgelegd)

/-- Art. 7:271 lid 9, laatste zin: moet er in plaats van de maatregel een wetsvoorstel komen? "Zo spoedig mogelijk"; een vaste termijn noemt de wet niet. -/
@[artikel "7:271" 9]
def art7_271_wetsvoorstel (overgelegd : Dag) (wensen : List Kamerwens) : Bool := wensen.any (·.telt overgelegd)

/-- **Dertig Tweede Kamerleden kunnen afdwingen dat de wetgever zelf beslist wie tijdelijk mag huren**; negenentwintig niet, en na vier weken ook niet meer. -/
theorem art7_271_lid9_dertig : let o := Datum.nr ⟨2026, 3, 2⟩; let w (n : Nat) (d : Dag) : Kamerwens := { leden := n, grondwettelijkAantal := 150, op := d }
    art7_271_voordracht o [] (o + 29) = true ∧ art7_271_voordracht o [] (o + 28) = false ∧ art7_271_voordracht o [w 30 (o + 28)] (o + 60) = false ∧ art7_271_voordracht o [w 29 o] (o + 60) = true ∧ art7_271_voordracht o [w 30 (o + 29)] (o + 60) = true ∧
    art7_271_voordracht o [{ doorKamer := true, grondwettelijkAantal := 75, op := o }] (o + 60) = false := by decide +kernel

/-- **Een Kamer die al voor de overlegging om een wet vroeg, moet dat daarna herhalen** (art. 7:271 lid 9, naar de letter). Overgelegd op 2 maart 2026, gevraagd op 16 februari: vanaf 31 maart kan de maatregel worden voorgedragen en komt er geen wetsvoorstel. -/
theorem art7_271_lid9_teVroeg : let o := Datum.nr ⟨2026, 3, 2⟩; let w (d : Dag) : Kamerwens := { doorKamer := true, grondwettelijkAantal := 150, op := d }; let feb := Datum.nr ⟨2026, 2, 16⟩; let maart := Datum.nr ⟨2026, 3, 31⟩
    (w feb).telt o = false ∧ (w (o - 1)).telt o = false ∧ (w o).telt o = true ∧ art7_271_voordracht o [w feb] maart = true ∧ art7_271_voordracht o [w feb] (maart - 1) = false ∧ art7_271_wetsvoorstel o [w feb] = false ∧ art7_271_voordracht o [w feb, w o] maart = false := by decide +kernel

/-- **Na vier weken staat vast wie het regelt: de regering of de wetgever**, nooit allebei. Een Kamer die op tijd om een wet vraagt, krijgt een wetsvoorstel (art. 7:271 lid 9, laatste zin). -/
theorem art7_271_lid9_wetOfMaatregel (o d : Dag) (w : List Kamerwens) (h : huurtermijnEinde o (.weken 4) < d) : art7_271_voordracht o w d = !art7_271_wetsvoorstel o w ∧ art7_271_wetsvoorstel o ({ doorKamer := true, grondwettelijkAantal := 75, op := o } :: w) = true := by
  have h' : o ≤ huurtermijnEinde o (.weken 4) := by
    simp only [huurtermijnEinde]
    cases he : AlgemeneTermijnenwet.einddag o (.weken 4) with
    | none => exact Nat.le_refl _
    | some e => exact Nat.le_trans (Nat.le_add_right ..) (AlgemeneTermijnenwet.einddag_nietVroeger o 4 e he)
  simp [art7_271_voordracht, art7_271_wetsvoorstel, h, Kamerwens.telt, h']

/-! ## De opzegging (art. 7:271 lid 3–8 en 10) -/

/-- Art. 7:277: de eerste dag waarop de verhuurder na een afwijzing opnieuw kan opzeggen. Bij verlenging voor onbepaalde tijd drie jaar nadat de beslissing onherroepelijk werd, bij verlenging voor bepaalde tijd drie maanden voor het einde (hier: als er vanaf die dag nog hoogstens drie maanden over zijn, geteld zoals in `Verkoopopzegging.voldoet`). -/
@[artikel "7:277" 1, artikel "7:277" 2]
def art7_277_magOpnieuw (onherroepelijk : Dag) (verlenging : Huurduur) (d : Dag) : Bool := match verlenging with
  | .onbepaald => decide (termijnEinde onherroepelijk 3 ≤ d)
  | .bepaald einde => decide (einde ≤ termijnEindeMaanden d 3)

/-- Wie opzegt. -/
@[artikel "7:271" 6]
inductive Opzegger where
  | huurder | verhuurder
  deriving DecidableEq, Repr

/-- Een opzegging van woonruimte (art. 7:271 lid 1 en 3–6). -/
@[artikel "7:271" 3, artikel "7:271" 4, artikel "7:271" 5, artikel "7:271" 6]
structure Woonopzegging where
  door : Opzegger
  op : Dag
  tegen : Dag
  /-- De dagen waarop huur moet worden betaald, op volgorde. -/
  betaaldagen : List Dag
  /-- Zoveel maanden liggen er tussen twee betaaldagen. -/
  betaalperiode : Nat := 1
  /-- Lid 4: bij exploot of aangetekende brief. -/
  exploitOfAangetekend : Bool := true
  /-- Lid 4: de partner is medehuurder (art. 7:266), en aan beiden is afzonderlijk opgezegd. -/
  partnerMedehuurder : Bool := false
  aanBeiden : Bool := false
  gronden : List Huurgrond := []
  /-- Zoveel hele jaren heeft de huurder de woning ononderbroken in gebruik. -/
  jarenInGebruik : Nat := 0
  /-- Lid 1 en 2: de huur is voor bepaalde tijd aangegaan, en die tijd is nog niet door een huur voor onbepaalde tijd gevolgd. -/
  bepaaldeTijd : Option Tijdelijkehuur := none
  /-- Lid 5: de verhuurder vroeg de huurder bij de opzegging om binnen zes weken te zeggen of hij toestemt. -/
  antwoordGevraagd : Bool := true
  /-- Art. 7:277: de rechter wees eerder een vordering af en verlengde de huur: de dag waarop dat onherroepelijk werd, en voor hoe lang. -/
  eerderVerlengd : Option (Dag × Huurduur) := none
  deriving DecidableEq, Repr

namespace Woonopzegging

/-- Art. 7:271 lid 6: de opzegtermijn in maanden. Huurder: de betaalperiode, tussen een en drie maanden. Verhuurder: drie maanden, een maand meer voor elk jaar, hoogstens zes. -/
@[artikel "7:271" 6]
def termijn (o : Woonopzegging) : Nat := match o.door with
  | .huurder => min 3 (max 1 o.betaalperiode)
  | .verhuurder => min 6 (3 + o.jarenInGebruik)

/-- Art. 7:271 lid 5: is de opzegging nietig? Alleen die van de verhuurder, zonder grond of met alleen gronden die de wet niet noemt. Tijdens de proeftijd van een hospita geldt lid 5 niet (art. 7:232 lid 3). -/
@[artikel "7:271" 5]
def nietig (o : Woonopzegging) (h : Woonhuur) : Bool := o.door == .verhuurder && h.geldt .opzeggingsgronden o.op && !o.gronden.any (·.wettelijk)

/-- Art. 7:271 lid 1 en 2: de laatste dag van de bepaalde tijd waar deze opzegging niet vóór kan werken; `none`: die grens is er niet. Bij een echt tijdelijke huur (lid 2, vierde zin) mag de huurder eerder weg, de verhuurder niet. -/
@[artikel "7:271" 1, artikel "7:271" 2]
def gebondenTot (o : Woonopzegging) : Option Dag := o.bepaaldeTijd.bind fun t => if o.door == .huurder && t.echtTijdelijk then none else some t.einde

/-- Art. 7:277: zegt de verhuurder te vroeg opnieuw op, nadat de rechter de huur had verlengd? Zo'n opzegging werkt niet; art. 7:271 lid 7 herstelt alleen strijd met lid 1, 4 en 6 van dat artikel. In de proeftijd van een hospita geldt art. 7:277 niet (art. 7:232 lid 3). -/
@[artikel "7:277" 1, artikel "7:277" 2, artikel "7:232" 3]
def teVroegOpnieuw (o : Woonopzegging) (h : Woonhuur) : Bool := o.door == .verhuurder && h.geldt .beslissingRechter o.op && o.eerderVerlengd.any fun (vast, verlenging) => !art7_277_magOpnieuw vast verlenging o.op

/-- Dezelfde opzegging voor de gewone regels van art. 7:228. Die gelden waar afdeling 5 niet geldt, zoals bij een vakantiehuis (art. 7:232 lid 1 en 2). -/
@[artikel "7:228" 2, artikel "7:232" 2]
def gewoon (o : Woonopzegging) : Huuropzegging := { op := o.op, tegen := o.tegen, betaaldagen := o.betaaldagen }

/-- Art. 7:228 met 7:232 lid 1 en 2: de dag waartegen de opzegging werkt als afdeling 5 niet geldt. `none`: zij werkt niet, omdat de huur voor bepaalde tijd is en dus vanzelf afloopt, of omdat zij niet aan art. 7:228 lid 2 voldoet. Terugwerken kan niet. -/
@[artikel "7:228" 1, artikel "7:228" 2, artikel "7:232" 2]
def gewoonTegen (o : Woonopzegging) (h : Woonhuur) : Option Dag := if o.bepaaldeTijd.isNone && o.gewoon.gewoonGeldig h.object then some (max o.op o.tegen) else none

/-- Art. 7:271 lid 1 tot en met 6: is de opzegging van huur `h` helemaal volgens de regels? Waar afdeling 5 niet geldt, zoals bij gebruik van korte duur, telt alleen art. 7:228 (`gewoonTegen`). Dat de opzegging aan beide partners afzonderlijk moet worden gedaan (lid 4) en dat de huurder om antwoord wordt gevraagd (lid 5), geldt alleen voor de verhuurder; lid 5 geldt niet tijdens de proeftijd van een hospita. Na een verlenging door de rechter moet de verhuurder wachten (art. 7:277).
Leeskeuze: een termijn "niet korter dan een maand" loopt van datum tot datum, en van 31 januari dus tot 28 februari, zoals bij art. 7:228 lid 2. Andere lezing: het moet een volle maand zijn, dus tot 1 maart. -/
@[artikel "7:271" 1, artikel "7:271" 2, artikel "7:271" 3, artikel "7:271" 4, artikel "7:271" 5, artikel "7:271" 6, artikel "7:232" 2]
def volgensRegels (o : Woonopzegging) (h : Woonhuur) : Bool := if !h.afdeling5 then o.gewoonTegen h == some o.tegen else
  o.betaaldagen.contains o.tegen && o.gebondenTot.all (· < o.tegen) && o.exploitOfAangetekend && (o.door == .huurder || !o.partnerMedehuurder || o.aanBeiden) && decide (maandenLater o.op o.termijn ≤ o.tegen) &&
    !o.nietig h && !o.teVroegOpnieuw h && (o.door == .huurder || !h.geldt .opzeggingsgronden o.op || o.antwoordGevraagd)

/-- Art. 7:271 lid 7: de dag waartegen de opzegging werkt. Een verkeerde dag of een te korte termijn maakt haar niet ongeldig: zij geldt tegen de eerste goede dag. Dat zegt het lid ook van een opzegging die niet aangetekend was. Het noemt lid 3 niet;
leeskeuze: voor een huur voor onbepaalde tijd geldt hetzelfde. Waar afdeling 5 niet geldt, werkt zij volgens art. 7:228. `none`: zij werkt niet, bijvoorbeeld omdat zij nietig is (lid 5; dat herstelt lid 7 niet) of omdat de verhuurder na een verlenging door de rechter te vroeg opnieuw opzegt (art. 7:277). -/
@[artikel "7:271" 7, artikel "7:232" 2]
def werktTegen (o : Woonopzegging) (h : Woonhuur) : Option Dag := if !h.afdeling5 then o.gewoonTegen h else if o.nietig h || o.teVroegOpnieuw h then none else o.betaaldagen.find? fun b => decide (o.tegen ≤ b) && decide (maandenLater o.op o.termijn ≤ b) && o.gebondenTot.all (· < b)

/-- Art. 7:271 lid 5: tot en met welke dag de huurder mag antwoorden of hij toestemt: zes weken na de opzegging. Zo lang moet de verhuurder wachten voordat hij naar de rechter kan (art. 7:272 lid 2), ook als hij het antwoord niet had gevraagd. -/
@[artikel "7:271" 5, artikel "7:272" 2]
def antwoordUiterlijk (o : Woonopzegging) : Dag := huurtermijnEinde o.op (.weken 6)

end Woonopzegging

/-- Eerste dag van de maanden april tot en met december 2026. -/
def betaaldagen2026 : List Dag := (List.range 9).map fun n => Datum.nr ⟨2026, 4 + n, 1⟩

/-- **De huurder kan met een maand weg, de verhuurder heeft er minstens drie nodig, en zes na drie jaar wonen.** Wie de huur per kwartaal betaalt, heeft een opzegtermijn van drie maanden, en per jaar ook. -/
theorem art7_271_termijnen : let o : Woonopzegging := { door := .huurder, op := 0, tegen := 0, betaaldagen := [] }; let v := { o with door := .verhuurder }
    o.termijn = 1 ∧ Woonopzegging.termijn { o with betaalperiode := 0 } = 1 ∧ Woonopzegging.termijn { o with betaalperiode := 3 } = 3 ∧ Woonopzegging.termijn { o with betaalperiode := 12 } = 3 ∧ Woonopzegging.termijn v = 3 ∧ Woonopzegging.termijn { v with jarenInGebruik := 1 } = 4 ∧
    Woonopzegging.termijn { v with jarenInGebruik := 3 } = 6 ∧ Woonopzegging.termijn { v with jarenInGebruik := 20 } = 6 := by decide

/-- **Op 10 maart opgezegd "per 1 april": dat werkt dan pas tegen 1 mei.** De opzegging is niet voor niets geweest. Midden in de maand vertrekken kan ook niet; de huur loopt tot de volgende betaaldag. Een opzegging van de verhuurder zonder reden wordt zo niet gered: die is nietig (lid 5). -/
theorem art7_271_lid7_eenMaand : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let jaar (tot : Dag) : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := tot }; let o : Woonopzegging := { door := .huurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 4, 1⟩, betaaldagen := betaaldagen2026 }
    o.volgensRegels h = false ∧ o.werktTegen h = some (Datum.nr ⟨2026, 5, 1⟩) ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩ } h = true ∧ Woonopzegging.werktTegen { o with op := Datum.nr ⟨2026, 3, 1⟩ } h = some (Datum.nr ⟨2026, 4, 1⟩) ∧
    Woonopzegging.werktTegen { o with tegen := Datum.nr ⟨2026, 6, 15⟩ } h = some (Datum.nr ⟨2026, 7, 1⟩) ∧ Woonopzegging.werktTegen { o with door := .verhuurder, jarenInGebruik := 2, gronden := [.omgevingsplan true true] } h = some (Datum.nr ⟨2026, 9, 1⟩) ∧
    Woonopzegging.werktTegen { o with door := .verhuurder, jarenInGebruik := 2 } h = none ∧ Woonopzegging.werktTegen { o with door := .verhuurder, jarenInGebruik := 2, gronden := [.anders] } h = none ∧
    Woonopzegging.werktTegen { o with bepaaldeTijd := some (jaar (Datum.nr ⟨2026, 9, 30⟩)) } h = some (Datum.nr ⟨2026, 10, 1⟩) ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, exploitOfAangetekend := false } h = false ∧
    Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 6, 15⟩ } h = false ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, bepaaldeTijd := some (jaar (Datum.nr ⟨2026, 5, 1⟩)) } h = false ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, bepaaldeTijd := some (jaar (Datum.nr ⟨2026, 4, 30⟩)) } h = true := by decide +kernel

/-- **Wie de huurder er niet uit kreeg, kan het niet meteen nog eens proberen** (art. 7:277 lid 2). Verlengd voor onbepaalde tijd op 1 maart 2026: een opzegging van 10 maart 2026 doet niets, ook niet na zes weken. Werd dat vonnis drie jaar eerder onherroepelijk, dan mag het wel. De huurder zelf hoeft niet te wachten. -/
theorem art7_277_teVroeg : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let op := Datum.nr ⟨2026, 3, 10⟩; let okt := Datum.nr ⟨2026, 10, 1⟩
    let o (vast : Dag) : Woonopzegging := { door := .verhuurder, op, tegen := okt, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true], eerderVerlengd := some (vast, .onbepaald) }; let maart := Datum.nr ⟨2026, 3, 1⟩; let drie := Datum.nr ⟨2023, 3, 10⟩
    (o maart).volgensRegels h = false ∧ (o maart).werktTegen h = none ∧ (o drie).volgensRegels h = true ∧ (o drie).werktTegen h = some okt ∧ (o (drie + 1)).werktTegen h = none ∧ Woonopzegging.werktTegen { o maart with door := .huurder } h = some okt ∧
    Woonopzegging.volgensRegels { o maart with eerderVerlengd := some (maart, .bepaald (Datum.nr ⟨2026, 6, 10⟩)) } h = true := by decide +kernel

/-- **Is de 28e de betaaldag, dan kan een huurder nog op 31 januari opzeggen tegen 28 februari** (art. 7:271 lid 6, gekozen lezing). Op 1 februari is het te laat en wordt het 28 maart. -/
theorem art7_271_lid6_eindeJanuari : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let feb := Datum.nr ⟨2027, 2, 28⟩; let mrt := Datum.nr ⟨2027, 3, 28⟩; let o (op : Dag) : Woonopzegging := { door := .huurder, op, tegen := feb, betaaldagen := [feb, mrt] }
    (o (Datum.nr ⟨2027, 1, 31⟩)).volgensRegels h = true ∧ (o (Datum.nr ⟨2027, 2, 1⟩)).volgensRegels h = false ∧ (o (Datum.nr ⟨2027, 2, 1⟩)).werktTegen h = some mrt := by decide +kernel

/-- **Een stel dat samen huurt, krijgt twee brieven van de verhuurder, maar mag zelf met één brief opzeggen** (art. 7:271 lid 4, tweede zin): die eis gaat over de opzegging áán hen. -/
theorem art7_271_lid4_tweeBrieven : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let v : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true], jarenInGebruik := 6, partnerMedehuurder := true, aanBeiden := true }
    v.volgensRegels h = true ∧ Woonopzegging.volgensRegels { v with aanBeiden := false } h = false ∧ Woonopzegging.volgensRegels { v with aanBeiden := false, partnerMedehuurder := false } h = true ∧ Woonopzegging.volgensRegels { v with aanBeiden := false, door := .huurder, gronden := [] } h = true := by decide +kernel

/-- **De verhuurder moet in de brief een reden geven én om een antwoord vragen** (art. 7:271 lid 5). Vergeet hij de reden, dan is de opzegging nietig; vergeet hij de vraag, dan is zij niet volgens de regels, maar nietigheid noemt de wet daar niet bij. Een hospita hoeft in de proeftijd geen van beide. -/
theorem art7_271_lid5_vraag : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2026, 1, 1⟩ }; let v : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 7, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    v.volgensRegels h = true ∧ Woonopzegging.volgensRegels { v with antwoordGevraagd := false } h = false ∧ Woonopzegging.nietig { v with antwoordGevraagd := false } h = false ∧ Woonopzegging.volgensRegels { v with gronden := [] } h = false ∧ Woonopzegging.nietig { v with gronden := [] } h = true ∧
    Woonopzegging.volgensRegels { v with door := .huurder, antwoordGevraagd := false } h = true ∧ Woonopzegging.volgensRegels { v with antwoordGevraagd := false, gronden := [] } { h with object := voorbeeldKamer, bijVerhuurderInHuis := true } = true := by decide +kernel

/-- **Wie een echt tijdelijk contract heeft, mag eerder weg; de verhuurder mag er niet eerder vanaf** (art. 7:271 lid 2, vierde zin). Contract tot en met 31 december 2026, op 10 maart opgezegd: de huurder is op 1 mei vrij. Hoort hij niet bij een aangewezen categorie, dan zit ook hij vast tot het einde (lid 1). -/
theorem art7_271_lid2_eerderWeg : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2026, 1, 1⟩ }; let t : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 12, 31⟩, categorie := true }; let mei := Datum.nr ⟨2026, 5, 1⟩
    let o : Woonopzegging := { door := .huurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := mei, betaaldagen := betaaldagen2026 ++ [Datum.nr ⟨2027, 1, 1⟩], bepaaldeTijd := some t }; let v : Woonopzegging := { o with door := .verhuurder, gronden := [.omgevingsplan true true] }
    o.volgensRegels h = true ∧ o.werktTegen h = some mei ∧ Woonopzegging.volgensRegels { o with bepaaldeTijd := some { t with categorie := false } } h = false ∧ Woonopzegging.werktTegen { o with bepaaldeTijd := some { t with categorie := false } } h = some (Datum.nr ⟨2027, 1, 1⟩) ∧
    v.werktTegen h = some (Datum.nr ⟨2027, 1, 1⟩) ∧ Woonopzegging.volgensRegels { v with tegen := Datum.nr ⟨2026, 7, 1⟩ } h = false := by decide +kernel

/-- **Naar de letter werkt zelfs een opzegging per app**: art. 7:271 lid 7 noemt ook strijd met lid 4, over de aangetekende brief. Waardeloos is de opzegging van de verhuurder wel als er geen grond in staat, of alleen een die de wet niet noemt (lid 5), en als hij na een verlenging door de rechter te vroeg opnieuw opzegt (art. 7:277). -/
theorem art7_271_lid7_vorm (o : Woonopzegging) (h : Woonhuur) (b p a : Bool) : ({ o with exploitOfAangetekend := b, partnerMedehuurder := p, aanBeiden := a } : Woonopzegging).werktTegen h = o.werktTegen h := rfl

/-- **"Ik wil u eruit" zonder reden is nietig, tenzij het een kamer bij de verhuurder thuis is in de eerste negen maanden.** De huurder hoeft nooit een reden te geven. -/
theorem art7_271_lid5_reden : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2026, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 7, 1⟩, betaaldagen := betaaldagen2026 }
    o.nietig h = true ∧ Woonopzegging.nietig { o with gronden := [.anders] } h = true ∧ Woonopzegging.nietig { o with gronden := [.anders, .omgevingsplan true true] } h = false ∧ Woonopzegging.nietig { o with door := .huurder } h = false ∧
    o.nietig { h with object := voorbeeldKamer, bijVerhuurderInHuis := true } = false := by decide +kernel

/-- Een beding over het einde van de huur (art. 7:271 lid 8). -/
@[artikel "7:271" 8]
inductive Eindebeding where
  /-- De opzegtermijn van de huurder, in maanden. -/
  | termijnHuurder (maanden : Nat)
  /-- De opzegtermijn van de verhuurder, in maanden. -/
  | termijnVerhuurder (maanden : Nat)
  /-- De huur eindigt zonder opzegging. -/
  | zonderOpzegging
  /-- Een andere afwijking van art. 7:271. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:271 lid 8: is het beding geldig? Alleen een kortere termijn voor de huurder en een langere voor de verhuurder mogen. `o`: de opzegging waarop het wordt toegepast. -/
@[artikel "7:271" 8]
def Eindebeding.geldigheid (e : Eindebeding) (o : Woonopzegging) : Geldigheid := match e with
  | .termijnHuurder n => if n ≤ ({ o with door := .huurder } : Woonopzegging).termijn then .geldig else .nietig
  | .termijnVerhuurder n => if ({ o with door := .verhuurder } : Woonopzegging).termijn ≤ n then .geldig else .nietig
  | .zonderOpzegging | .anders => .nietig

/-- **"Opzegtermijn voor beide partijen: twee maanden" is voor allebei nietig**: voor de huurder te lang, voor de verhuurder te kort. -/
theorem art7_271_lid8_tweeMaanden : let o : Woonopzegging := { door := .huurder, op := 0, tegen := 0, betaaldagen := [] }
    (Eindebeding.termijnHuurder 2).geldigheid o = .nietig ∧ (Eindebeding.termijnVerhuurder 2).geldigheid o = .nietig ∧ (Eindebeding.termijnHuurder 0).geldigheid o = .geldig ∧ (Eindebeding.termijnHuurder 1).geldigheid o = .geldig ∧ (Eindebeding.termijnVerhuurder 3).geldigheid o = .geldig ∧
    (Eindebeding.termijnVerhuurder 12).geldigheid o = .geldig ∧ Eindebeding.zonderOpzegging.geldigheid o = .nietig ∧ Eindebeding.anders.geldigheid o = .nietig := by decide

/-! ## Doorlopen tot de rechter beslist (art. 7:271 lid 10, 7:272 en 7:273) -/

/-- Wat de rechter beslist (art. 7:273 lid 2 en 3). -/
@[artikel "7:273" 2, artikel "7:273" 3]
inductive Woonbeslissing where
  /-- Lid 3: toegewezen; de huur eindigt met de ontruiming op deze dag. -/
  | toegewezen (ontruiming : Dag)
  /-- Lid 2: afgewezen; de huur is verlengd, voor onbepaalde tijd of tot en met een dag. -/
  | afgewezen (verlenging : Huurduur)
  deriving DecidableEq, Repr

/-- Art. 7:230a lid 7, 7:273 lid 3, 7:296 lid 5 en 7:301 lid 4, telkens de laatste zin: de vaststelling van de dag van ontruiming "geldt als een veroordeling tot ontruiming tegen dat tijdstip". De verhuurder hoeft de ontruiming dus niet apart te vorderen. `none`: deze beslissing bevat geen veroordeling. -/
@[artikel "7:230a" 7, artikel "7:273" 3, artikel "7:296" 5, artikel "7:301" 4]
def Huurbeslissing.ontruimingsveroordeling (b : Huurbeslissing) (ontruiming : Dag) : Option Dag := match b with
  | .woonhuurEindigt | .bedrijfshuurEindigt | .korteHuurEindigt | .uitstelGeweigerd => some ontruiming
  | .uitstel | .naHuurcommissie | .woonhuurVerlengd => none

/-- Art. 7:273 lid 2 en 3: tot ontruiming tegen welke dag is de huurder veroordeeld? -/
@[artikel "7:273" 3]
def Woonbeslissing.ontruimingsveroordeling : Woonbeslissing → Option Dag
  | .toegewezen ontruiming => Huurbeslissing.woonhuurEindigt.ontruimingsveroordeling ontruiming
  | .afgewezen _ => none

/-- **Wint de verhuurder, dan heeft hij meteen een vonnis om te ontruimen**, bij een woning, een winkel en een pop-up (art. 7:273 lid 3, 7:296 lid 5 en 7:301 lid 4). Verliest hij, dan niet. Ook een kantoorhuurder die geen uitstel krijgt, is meteen veroordeeld om op de bepaalde dag weg te zijn (art. 7:230a lid 7). -/
theorem art7_273_lid3_titel (o : Dag) (v : Huurduur) : (Woonbeslissing.toegewezen o).ontruimingsveroordeling = some o ∧ (Woonbeslissing.afgewezen v).ontruimingsveroordeling = none ∧ Huurbeslissing.bedrijfshuurEindigt.ontruimingsveroordeling o = some o ∧
    Huurbeslissing.korteHuurEindigt.ontruimingsveroordeling o = some o ∧ Huurbeslissing.woonhuurVerlengd.ontruimingsveroordeling o = none ∧ Huurbeslissing.naHuurcommissie.ontruimingsveroordeling o = none ∧
    Huurbeslissing.uitstel.ontruimingsveroordeling o = none ∧ Huurbeslissing.uitstelGeweigerd.ontruimingsveroordeling o = some o := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Hoe het na een opzegging loopt (art. 7:271 lid 10 en 7:272). -/
@[artikel "7:271" 10, artikel "7:272" 1, artikel "7:272" 2]
structure Woonverloop where
  huur : Woonhuur
  opzegging : Option Woonopzegging := none
  /-- De dag waarop de huurder na de opzegging schriftelijk toestemde. -/
  toegestemd : Option Dag := none
  /-- De dag waarop de verhuurder vorderde. -/
  gevorderd : Option Dag := none
  /-- De onherroepelijke beslissing, met de dag waarop zij dat werd. -/
  beslissing : Option (Dag × Woonbeslissing) := none
  /-- Lid 10: een beëindiging met wederzijds goedvinden: de dag van die afspraak en de afgesproken laatste dag. -/
  samenBeeindigd : Option (Dag × Dag) := none
  /-- Lid 2: de huur is een tijdelijke huur. -/
  tijdelijk : Option Tijdelijkehuur := none
  deriving DecidableEq, Repr

/-- Art. 7:272 lid 1 en 2: stemde de huurder "na de opzegging" en uiterlijk op dag `d` schriftelijk toe? Dat kan tot de rechter onherroepelijk beslist. Wees hij af, dan is de huur verlengd (art. 7:273 lid 2); wees hij toe, dan eindigt zij op het tijdstip dat hij vaststelde (lid 3). Wie daarna nog tekent, verandert dat niet; een einde in overleg kan dan wel (`samenBeeindigd`). -/
@[artikel "7:272" 1, artikel "7:272" 2, artikel "7:273" 2]
def Woonverloop.toestemmingOp (w : Woonverloop) (d : Dag) : Bool := w.opzegging.any fun o => w.toegestemd.any fun t => decide (o.op ≤ t) && decide (t ≤ d) &&
  w.beslissing.all (t < ·.1)

/-- Art. 7:271 lid 8 en 10: laat een afspraak om samen te beëindigen de huur op dag `d` nog lopen? Een afspraak van vóór de ingang telt alleen waar afdeling 5 niet geldt. -/
@[artikel "7:271" 8, artikel "7:271" 10, artikel "7:232" 2]
def Woonverloop.overlegLaatLopen (w : Woonverloop) (d : Dag) : Bool := w.samenBeeindigd.all fun (afgesproken, laatste) => (w.huur.afdeling5 && decide (afgesproken < w.huur.ingegaan)) || decide (d ≤ laatste)

/-- Art. 7:271 lid 1 en 2 met 7:228 lid 1: laat de afgesproken tijd de huur op dag `d` nog lopen, waar afdeling 5 geldt? Alleen een echt tijdelijke huur die op tijd is aangekondigd, loopt vanzelf af (`Tijdelijkehuur.duur`). -/
@[artikel "7:271" 1, artikel "7:271" 2]
def Woonverloop.tijdLaatLopen (w : Woonverloop) (d : Dag) : Bool := w.tijdelijk.all fun t => match t.duur with
  | .bepaald einde => decide (d ≤ einde)
  | .onbepaald => true

/-- Art. 7:272 lid 2: kan de verhuurder op dag `d` de rechter vragen het einde vast te stellen? Pas als hij zes weken na de opzegging geen schriftelijke toestemming heeft. Bij een opzegging in de proeftijd van een hospita geldt het artikel niet (art. 7:232 lid 3) en valt er niets vast te stellen: de huur eindigt gewoon. Na een onherroepelijke beslissing kan hij met dezelfde opzegging niet nog eens vorderen (art. 7:277 lid 1), en is de huur al in overleg geëindigd (art. 7:271 lid 10) of is een tijdelijke huur vanzelf afgelopen (art. 7:271 lid 2), dan valt er niets meer vast te stellen. Leeskeuze: of de negen maanden nog lopen, wordt gemeten op de dag van de opzegging, ook als de huur daarna pas eindigt.
Andere lezing: lid 3 zegt alleen "gedurende negen maanden", dus daarna geldt art. 7:272 ook voor een eerdere opzegging. -/
@[artikel "7:272" 2, artikel "7:232" 3]
def Woonverloop.kanVorderen (w : Woonverloop) (d : Dag) : Bool := w.opzegging.any fun o => o.door == .verhuurder && !o.nietig w.huur && !o.teVroegOpnieuw w.huur && w.huur.geldt .beslissingRechter o.op && decide (o.antwoordUiterlijk < d) && !w.toestemmingOp d && w.beslissing.all (d < ·.1) && w.overlegLaatLopen d && w.tijdLaatLopen d

/-- Art. 7:271 lid 10, 7:272 lid 1 en 7:273 lid 2 en 3: loopt de huur op dag `d` nog? Zegt de huurder op of stemt hij toe, dan eindigt zij tegen de opgezegde dag; stemt hij pas daarna toe, dan op de dag van zijn toestemming. Anders loopt zij door tot onherroepelijk is beslist, en daarna volgens die beslissing.
Tijdens de proeftijd van een hospita geldt art. 7:272 niet en eindigt zij gewoon. Een tijdelijke huur die op tijd is aangekondigd, eindigt vanzelf (art. 7:271 lid 2). Een einde in overleg telt alleen als het is afgesproken "nadat de huur is ingegaan"; daarvoor is het een nietig beding (lid 8).
Geldt afdeling 5 niet, zoals bij gebruik van korte duur (art. 7:232 lid 2), dan gelden de gewone regels (`Huurduur.gewoonLoopt`): een bepaalde tijd loopt vanzelf af, een opzegging werkt zonder rechter, en ook een vooraf afgesproken einde telt. -/
@[artikel "7:228" 1, artikel "7:232" 2, artikel "7:271" 2, artikel "7:271" 10, artikel "7:272" 1, artikel "7:273" 2, artikel "7:273" 3]
def Woonverloop.loopt (w : Woonverloop) (d : Dag) : Bool :=
  if !w.huur.afdeling5 then
    let tijdelijk := w.tijdelijk.orElse fun _ => w.opzegging.bind (·.bepaaldeTijd)
    w.overlegLaatLopen d && (tijdelijk.elim Huurduur.onbepaald fun t => .bepaald t.einde).gewoonLoopt w.huur.object (w.opzegging.map (·.gewoon)) d
  else
  w.overlegLaatLopen d && w.tijdLaatLopen d && match w.opzegging with
    | none => true
    | some o => o.nietig w.huur || (o.werktTegen w.huur).all fun t => decide (d < t) ||
        (o.door == .verhuurder && !w.toestemmingOp d && w.huur.geldt .beslissingRechter o.op && match w.beslissing with
          | none => true
          | some (vast, b) => decide (d < vast) || match b with
            | .toegewezen ontruiming => decide (d < ontruiming)
            | .afgewezen _ => true)

/-- **Na een opzegging door de verhuurder hoeft een huurder niets te doen: de huur loopt gewoon door.** Tekent hij voor akkoord, dan niet. Zegt hij zelf op, dan is het op de afgesproken dag voorbij, en een hospita hoeft in de proeftijd niet naar de rechter. -/
theorem art7_272_doorlopen : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true], jarenInGebruik := 6 }
    let w : Woonverloop := { huur := h, opzegging := some o }; let okt := Datum.nr ⟨2026, 10, 1⟩; let uitspraak := Datum.nr ⟨2027, 5, 1⟩
    w.loopt okt = true ∧ Woonverloop.loopt { w with toegestemd := some (Datum.nr ⟨2026, 4, 1⟩) } okt = false ∧ Woonverloop.loopt { w with toegestemd := some (Datum.nr ⟨2026, 4, 1⟩) } (okt - 1) = true ∧ Woonverloop.loopt { w with opzegging := some { o with door := .huurder } } okt = false ∧
    Woonverloop.loopt { w with opzegging := some { o with gronden := [] }, toegestemd := some okt } (okt + 500) = true ∧ Woonverloop.loopt { w with beslissing := some (uitspraak, .toegewezen (uitspraak + 30)) } (uitspraak + 29) = true ∧
    Woonverloop.loopt { w with beslissing := some (uitspraak, .toegewezen (uitspraak + 30)) } (uitspraak + 30) = false ∧ Woonverloop.loopt { w with beslissing := some (uitspraak, .afgewezen .onbepaald) } (uitspraak + 900) = true ∧
    Woonverloop.loopt { w with huur := { h with object := voorbeeldKamer, bijVerhuurderInHuis := true, ingegaan := Datum.nr ⟨2026, 1, 1⟩ } } okt = false ∧ Woonverloop.loopt { w with samenBeeindigd := some (Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 5, 31⟩) } (Datum.nr ⟨2026, 6, 1⟩) = false := by decide +kernel

/-- **De verhuurder moet zes weken op antwoord wachten.** Opgezegd op 10 maart 2026: vanaf 22 april kan hij naar de rechter, tenzij de huurder al toestemde of de opzegging nietig is. -/
theorem art7_272_zesWeken : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let w : Woonverloop := { huur := h, opzegging := some o }; let april := Datum.nr ⟨2026, 4, 22⟩
    w.kanVorderen april = true ∧ w.kanVorderen (april - 1) = false ∧ Woonverloop.kanVorderen { w with toegestemd := some april } april = false ∧ Woonverloop.kanVorderen { w with opzegging := some { o with gronden := [] } } april = false ∧ Woonverloop.kanVorderen { w with opzegging := some { o with door := .huurder } } april = false := by decide +kernel

/-- **Is de huur in overleg geëindigd, dan heeft de verhuurder bij de rechter niets meer te zoeken** (art. 7:271 lid 10 met 7:272 lid 2). Opgezegd op 10 maart 2026, samen beëindigd per 31 maart: op 22 april kan hij niet meer vorderen. Tot en met de afgesproken laatste dag kan het nog wel. Een afspraak van voor de ingang telt niet. -/
theorem art7_272_naOverleg : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let op := Datum.nr ⟨2026, 3, 10⟩; let o : Woonopzegging := { door := .verhuurder, op, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let april := Datum.nr ⟨2026, 4, 22⟩; let w (afgesproken laatste : Dag) : Woonverloop := { huur := h, opzegging := some o, samenBeeindigd := some (afgesproken, laatste) }
    (w (op + 5) (Datum.nr ⟨2026, 3, 31⟩)).kanVorderen april = false ∧ (w (op + 5) (Datum.nr ⟨2026, 3, 31⟩)).loopt april = false ∧ (w (op + 5) april).kanVorderen april = true ∧ (w (h.ingegaan - 1) (Datum.nr ⟨2026, 3, 31⟩)).kanVorderen april = true := by decide +kernel

/-- **Is een tijdelijke huur vanzelf afgelopen, dan valt er voor de rechter niets meer vast te stellen** (art. 7:271 lid 2 en 7:228 lid 1 met 7:272 lid 2). Huur tot en met 31 december 2026, op tijd aangekondigd en ook nog opgezegd: op 5 januari 2027 kan de verhuurder niet meer vorderen, op 31 december nog wel.
Kwam de aankondiging niet, of hoort de huurder niet bij een aangewezen categorie, dan loopt de huur door en kan hij wel vorderen. -/
theorem art7_272_naTijdelijk : let t : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 12, 31⟩, categorie := true, aangekondigd := some (Datum.nr ⟨2026, 11, 30⟩) }; let jan := Datum.nr ⟨2027, 1, 5⟩
    let w (t : Tijdelijkehuur) : Woonverloop := { huur := { object := voorbeeldHuis, ingegaan := t.begin_ }, tijdelijk := some t, opzegging := some { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2027, 1, 1⟩, betaaldagen := betaaldagen2026 ++ [Datum.nr ⟨2027, 1, 1⟩], gronden := [.omgevingsplan true true], bepaaldeTijd := some t } }
    (w t).loopt jan = false ∧ (w t).kanVorderen jan = false ∧ (w t).kanVorderen t.einde = true ∧ (w t).kanVorderen (t.einde + 1) = false ∧ (w { t with aangekondigd := none }).kanVorderen jan = true ∧ (w { t with aangekondigd := none }).loopt jan = true ∧
    (w { t with categorie := false }).kanVorderen jan = true := by decide +kernel

/-- **Een hospita die in de proeftijd opzegt, heeft bij de rechter niets te zoeken** (art. 7:232 lid 3 met 7:272 lid 2): de huur eindigt vanzelf. Zegt zij na de negen maanden op, dan moet zij wel naar de rechter en loopt de huur door. -/
theorem art7_272_lid2_hospita : let h : Woonhuur := { object := voorbeeldKamer, bijVerhuurderInHuis := true, ingegaan := Datum.nr ⟨2026, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 7, 1⟩, betaaldagen := betaaldagen2026, gronden := [.hospita true true] }
    let w : Woonverloop := { huur := h, opzegging := some o }; let later : Woonverloop := { huur := { h with ingegaan := Datum.nr ⟨2025, 1, 1⟩ }, opzegging := some o }
    w.kanVorderen (Datum.nr ⟨2026, 4, 22⟩) = false ∧ w.loopt (Datum.nr ⟨2026, 7, 1⟩) = false ∧ later.kanVorderen (Datum.nr ⟨2026, 4, 22⟩) = true ∧ later.loopt (Datum.nr ⟨2026, 7, 1⟩) = true := by decide +kernel

/-- **Pas als de huurder tekent, is het voorbij** (art. 7:272 lid 1). Opgezegd tegen 1 oktober, getekend op 1 december: in november loopt de huur nog. Een handtekening van vóór de opzegging telt niet. Is er niet opgezegd, dan is zij geen toestemming in de zin van dit lid; samen beëindigen kan dan wel (art. 7:271 lid 10). -/
theorem art7_272_lateToestemming : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let dec := Datum.nr ⟨2026, 12, 1⟩; let w (t : Dag) : Woonverloop := { huur := h, opzegging := some o, toegestemd := some t }
    (w dec).loopt (dec - 1) = true ∧ (w dec).loopt dec = false ∧ (w (o.op - 1)).loopt dec = true ∧ (w (o.op - 1)).kanVorderen dec = true ∧ (w o.op).loopt dec = false ∧
    (w o.op).toestemmingOp dec = true ∧ Woonverloop.toestemmingOp { w o.op with opzegging := none } dec = false := by decide +kernel

/-- **Een vertrekafspraak telt alleen als zij is gemaakt toen je er al huurde** (art. 7:271 lid 10): wie bij het contract al tekent voor de dag van vertrek, zit daar niet aan vast (lid 8). Een echt tijdelijke huur eindigt wel vanzelf, als de verhuurder op tijd schreef (lid 2). -/
theorem art7_271_lid10_vooraf : let i := Datum.nr ⟨2026, 1, 1⟩; let e := Datum.nr ⟨2026, 12, 31⟩; let w : Woonverloop := { huur := { object := voorbeeldHuis, ingegaan := i } }; let t : Tijdelijkehuur := { begin_ := i, einde := e, categorie := true, aangekondigd := some (Datum.nr ⟨2026, 11, 30⟩) }
    Woonverloop.loopt { w with samenBeeindigd := some (i - 1, e) } (e + 1) = true ∧ Woonverloop.loopt { w with samenBeeindigd := some (i, e) } (e + 1) = false ∧ Woonverloop.loopt { w with tijdelijk := some t } e = true ∧ Woonverloop.loopt { w with tijdelijk := some t } (e + 1) = false ∧
    Woonverloop.loopt { w with tijdelijk := some { t with aangekondigd := none } } (e + 1) = true ∧ Woonverloop.loopt { w with tijdelijk := some { t with categorie := false } } (e + 1) = true := by decide +kernel

/-- **Een vakantiehuis van 1 tot en met 14 juli is op 15 juli weer vrij, zonder brief en zonder rechter** (art. 7:232 lid 2 met 7:228). Een vooraf afgesproken vertrekdag telt dan ook. Is er geen einddatum, dan werkt een opzegging van de verhuurder op 10 maart tegen 1 mei gewoon tegen 1 mei, zonder reden.
Bij een gewoon huurhuis loopt de huur in al die gevallen door: zonder reden is die opzegging nietig, en met een reden schuift zij op naar 1 juli. -/
theorem art7_232_lid2_vakantiehuis : let juli (d : Nat) := Datum.nr ⟨2026, 7, d⟩; let mei := Datum.nr ⟨2026, 5, 1⟩; let kort : Woonhuur := { object := voorbeeldHuis, ingegaan := juli 1, naarAardKort := true }; let huis := { kort with naarAardKort := false }
    let t : Tijdelijkehuur := { begin_ := juli 1, einde := juli 14 }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := mei, betaaldagen := betaaldagen2026 }; let lang (h : Woonhuur) : Woonhuur := { h with ingegaan := Datum.nr ⟨2026, 1, 1⟩ }
    Woonverloop.loopt { huur := kort, tijdelijk := some t } (juli 14) = true ∧ Woonverloop.loopt { huur := kort, tijdelijk := some t } (juli 15) = false ∧ Woonverloop.loopt { huur := huis, tijdelijk := some t } (juli 15) = true ∧
    Woonverloop.loopt { huur := kort, samenBeeindigd := some (juli 1 - 9, juli 14) } (juli 15) = false ∧ Woonverloop.loopt { huur := huis, samenBeeindigd := some (juli 1 - 9, juli 14) } (juli 15) = true ∧
    o.werktTegen (lang kort) = some mei ∧ o.volgensRegels (lang kort) = true ∧ Woonverloop.loopt { huur := lang kort, opzegging := some o } (mei - 1) = true ∧ Woonverloop.loopt { huur := lang kort, opzegging := some o } mei = false ∧ Woonverloop.kanVorderen { huur := lang kort, opzegging := some o } mei = false ∧
    o.werktTegen (lang huis) = none ∧ Woonopzegging.werktTegen { o with gronden := [.omgevingsplan true true] } (lang huis) = some (juli 1) ∧ o.volgensRegels (lang huis) = false ∧ Woonverloop.loopt { huur := lang huis, opzegging := some o } (juli 1) = true ∧
    Woonopzegging.werktTegen { o with bepaaldeTijd := some t } (lang kort) = none ∧ Woonverloop.loopt { huur := lang kort, opzegging := some { o with bepaaldeTijd := some t } } (juli 14) = true := by decide +kernel

/-- **Wie na een gewonnen zaak toch nog tekent, maakt de oude opzegging niet weer levend** (art. 7:273 lid 2). De vordering is op 1 mei 2027 onherroepelijk afgewezen en de huur verlengd. Tekende de huurder daarvoor al, dan is zij wel geëindigd. Na de afwijzing kan de verhuurder ook niet opnieuw vorderen met dezelfde brief;
samen een einddag afspreken kan altijd. -/
theorem art7_273_lid2_uitgewerkt : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let vast := Datum.nr ⟨2027, 5, 1⟩; let later := Datum.nr ⟨2028, 1, 1⟩; let w : Woonverloop := { huur := h, opzegging := some o, beslissing := some (vast, .afgewezen .onbepaald) }
    Woonverloop.loopt { w with toegestemd := some later } (later + 100) = true ∧ Woonverloop.loopt { w with toegestemd := some vast } later = true ∧ Woonverloop.loopt { w with toegestemd := some (vast - 1) } (vast - 1) = false ∧
    w.kanVorderen (vast - 1) = true ∧ w.kanVorderen vast = false ∧ Woonverloop.loopt { w with samenBeeindigd := some (later, later) } (later + 1) = false := by decide +kernel

/-- **Wijst de rechter toe, dan geldt zijn datum, ook als de huurder daarna nog tekent** (art. 7:272 lid 1 en 7:273 lid 3). Onherroepelijk op 1 mei 2027, ontruiming op 31 mei: een handtekening van 10 mei maakt het niet eerder. Een handtekening van voor 1 mei wel. En wie te vroeg opnieuw opzegde, kan ook niet vorderen (art. 7:277). -/
theorem art7_273_lid3_datumRechter : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let mei (d : Nat) := Datum.nr ⟨2027, 5, d⟩; let w (t : Dag) : Woonverloop := { huur := h, opzegging := some o, toegestemd := some t, beslissing := some (mei 1, .toegewezen (mei 31)) }; let weer : Woonverloop := { huur := h, opzegging := some { o with eerderVerlengd := some (Datum.nr ⟨2026, 3, 1⟩, .onbepaald) } }
    (w (mei 10)).loopt (mei 10) = true ∧ (w (mei 10)).loopt (mei 30) = true ∧ (w (mei 10)).loopt (mei 31) = false ∧ (w (mei 1)).loopt (mei 30) = true ∧ (w (mei 1 - 1)).loopt (mei 1) = false ∧
    weer.kanVorderen (Datum.nr ⟨2026, 4, 22⟩) = false ∧ weer.loopt (mei 31) = true := by decide +kernel

/-- **Zegt een hospita binnen de negen maanden op, dan eindigt de huur ook als de opgezegde dag daarna valt** (art. 7:232 lid 3, gekozen lezing). Ingetrokken op 15 januari 2026 en opgezegd op 1 september tegen 1 december: voorbij. Ook 14 oktober, de laatste dag van de negende maand, is op tijd. Opgezegd op 15 oktober: dan moet zij naar de rechter. -/
theorem art7_232_lid3_peildag : let h : Woonhuur := { object := voorbeeldKamer, bijVerhuurderInHuis := true, ingegaan := Datum.nr ⟨2026, 1, 15⟩ }; let feb := Datum.nr ⟨2027, 2, 1⟩; let dec := Datum.nr ⟨2026, 12, 1⟩
    let w (op tegen : Dag) : Woonverloop := { huur := h, opzegging := some { door := .verhuurder, op, tegen, betaaldagen := betaaldagen2026 ++ [feb], gronden := [.hospita true true] } }
    (w (Datum.nr ⟨2026, 9, 1⟩) dec).loopt (dec - 1) = true ∧ (w (Datum.nr ⟨2026, 9, 1⟩) dec).loopt dec = false ∧ (w (Datum.nr ⟨2026, 9, 1⟩) dec).kanVorderen dec = false ∧
    (w (Datum.nr ⟨2026, 10, 14⟩) feb).loopt feb = false ∧ (w (Datum.nr ⟨2026, 10, 15⟩) feb).loopt feb = true ∧ (w (Datum.nr ⟨2026, 10, 15⟩) feb).kanVorderen dec = true := by decide +kernel

/-- Zonder opzegging valt er niets te vorderen. -/
theorem art7_272_zonderOpzegging (h : Woonhuur) (d : Dag) : ({ huur := h } : Woonverloop).kanVorderen d = false ∧ ({ huur := h } : Woonverloop).loopt d = true := by simp [Woonverloop.kanVorderen, Woonverloop.overlegLaatLopen, Woonverloop.tijdLaatLopen, Woonverloop.loopt, Huurduur.gewoonLoopt, Option.orElse]

/-- Art. 7:273 lid 1: kan de rechter toewijzen? Hij kijkt alleen naar de gronden die in de opzegging staan. -/
@[artikel "7:273" 1]
def Woonopzegging.toewijsbaar (o : Woonopzegging) (v : Verhuurobject) (d : Dag) : Bool := o.gronden.any (·.toewijsbaar v o.op o.tegen d)

/-- **Wie "eigen gebruik" schrijft, kan bij de rechter niet alsnog over de overlast beginnen.** Zonder goede grond in de brief wint hij niet, wat er verder ook speelt. -/
theorem art7_273_andereGrond (o : Woonopzegging) (v : Verhuurobject) (d : Dag) (h : o.gronden = [.eigenGebruik { gebruik := .zelf true, dringendNodig := false, passendeWoonruimte := true }]) : o.toewijsbaar v d = false ∧
    ({ o with gronden := .slechtHuurderschap { goedHuurder := false } :: o.gronden } : Woonopzegging).toewijsbaar v d = true := by
  simp [Woonopzegging.toewijsbaar, h, Huurgrond.toewijsbaar]

/-- **Verliest de verhuurder, dan heeft de huurder drie jaar rust**, tenzij de rechter maar voor een bepaalde tijd verlengde. -/
theorem art7_277_rust : let u := Datum.nr ⟨2026, 3, 1⟩
    art7_277_magOpnieuw u .onbepaald (Datum.nr ⟨2029, 3, 1⟩) = true ∧ art7_277_magOpnieuw u .onbepaald (Datum.nr ⟨2029, 2, 28⟩) = false ∧ art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 3, 1⟩)) (Datum.nr ⟨2026, 12, 1⟩) = true ∧ art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 3, 1⟩)) (Datum.nr ⟨2026, 11, 30⟩) = false ∧
    art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 5, 31⟩)) (Datum.nr ⟨2027, 2, 28⟩) = true ∧ art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 5, 31⟩)) (Datum.nr ⟨2027, 2, 27⟩) = false ∧
    art7_277_magOpnieuw (Datum.nr ⟨2025, 2, 28⟩) .onbepaald (Datum.nr ⟨2028, 2, 28⟩) = false ∧ art7_277_magOpnieuw (Datum.nr ⟨2025, 2, 28⟩) .onbepaald (Datum.nr ⟨2028, 2, 29⟩) = true := by decide +kernel

/-! ## Verhuiskosten (art. 7:275) -/

/-- Art. 7:275 lid 1: kan de rechter een tegemoetkoming in de verhuiskosten vaststellen? Bij eigen gebruik en bij een functie uit het omgevingsplan. -/
@[artikel "7:275" 1]
def Huurgrond.tegemoetkomingMogelijk : Huurgrond → Bool
  | .eigenGebruik _ | .omgevingsplan .. => true
  | _ => false

/-- Art. 7:275 lid 3: moet de verhuurder in de verhuiskosten bijdragen? Bij renovatie en bij een functie uit het omgevingsplan, ook zonder dat de rechter het zegt. -/
@[artikel "7:275" 3]
def Huurgrond.bijdrageVerplicht : Huurgrond → Bool
  | .eigenGebruik e => match e.gebruik with
    | .renovatie _ => true
    | _ => false
  | .omgevingsplan .. => true
  | _ => false

/-- Art. 7:275 lid 4: geldt er een vaste minimumbijdrage? Voor een zelfstandige woning, een woonwagen, een standplaats en, anders dan bij art. 7:220 lid 6, een ligplaats. -/
@[artikel "7:275" 4]
def Verhuurobject.minimumBijEinde (v : Verhuurobject) : Bool := v.minimumBijRenovatie || v == .ligplaats

/-- Art. 7:275 lid 3–5: wat de verhuurder ten minste betaalt, in euro. `minimum`: het bedrag uit de ministeriële regeling in centen, `gemeente`: wat de gemeente geeft. -/
@[artikel "7:275" 3, artikel "7:275" 4, artikel "7:275" 5]
def Huurgrond.minimumbijdrage (g : Huurgrond) (v : Verhuurobject) (minimum gemeente : Nat) : Nat := if g.bijdrageVerplicht && v.minimumBijEinde then heleEuros minimum - gemeente else 0

/-- Art. 7:275 lid 4: het minimum in hele euro's na de jaarlijkse wijziging "voor zover de consumentenprijsindex daartoe aanleiding geeft". `minimum`: het vorige bedrag in centen; `indexOud` en `indexNieuw`: de index die bij het vorige en bij het nieuwe bedrag hoort. -/
@[artikel "7:275" 4]
def art7_275_geindexeerd (minimum indexOud indexNieuw : Nat) : Nat := heleEuros (minimum * indexNieuw / indexOud)

/-- Art. 7:275 lid 4: is de wijziging van jaar `jaar` op tijd? Voor 1 maart. -/
@[artikel "7:275" 4]
def art7_275_wijzigingOpTijd (jaar : Nat) (gewijzigd : Dag) : Bool := decide (Datum.nr ⟨jaar, 1, 1⟩ ≤ gewijzigd) && decide (gewijzigd < Datum.nr ⟨jaar, 3, 1⟩)

/-- **De verhuisvergoeding groeit elk jaar mee met de prijzen**, op hele euro's afgerond, en het nieuwe bedrag moet er vóór 1 maart zijn. Stijgen de prijzen niet, dan blijft het gelijk. De bedragen zijn verzonnen. -/
theorem art7_275_lid4_index : art7_275_geindexeerd 700000 100 103 = 7210 ∧ art7_275_geindexeerd 700000 100 100 = 7000 ∧ art7_275_geindexeerd 700100 1000 1033 = 7232 ∧ art7_275_wijzigingOpTijd 2027 (Datum.nr ⟨2027, 2, 28⟩) = true ∧ art7_275_wijzigingOpTijd 2027 (Datum.nr ⟨2027, 1, 1⟩) = true ∧ art7_275_wijzigingOpTijd 2027 (Datum.nr ⟨2027, 3, 1⟩) = false ∧
    art7_275_wijzigingOpTijd 2027 (Datum.nr ⟨2026, 12, 31⟩) = false := by decide +kernel

/-- Art. 7:275 lid 2 en 7:297 lid 2 en 3: de verhuurder schrikt van het voorgenomen bedrag en trekt binnen de gestelde termijn in. Dan beslist de rechter alleen nog over de proceskosten en loopt de huur door. `termijnTot`: de laatste dag van die termijn; `none`: de rechter maakte geen voornemen bekend. Bij woonruimte trekt de verhuurder
de opzegging in (`Woonverloop.naIntrekking`), bij bedrijfsruimte de vordering (`Bedrijfsverloop.naIntrekking`). -/
@[artikel "7:275" 2, artikel "7:297" 2, artikel "7:297" 3]
def alleenProceskosten (termijnTot ingetrokken : Option Dag) : Bool := termijnTot.any fun t => ingetrokken.any (· ≤ t)

/-- Art. 7:275 lid 2 en 7:297 lid 2: kan de rechter op dag `d` een bedrag voor de verhuiskosten vaststellen? Bij bedrijfsruimte moet hij zijn voornemen eerst bekendmaken en een termijn geven ("brengt … ter kennis"); bij woonruimte kan hij dat doen, maar het hoeft niet. Gaf hij een termijn, dan wacht hij die af. -/
@[artikel "7:275" 2, artikel "7:297" 2]
def verhuiskostenVaststellen (bedrijfsruimte : Bool) (termijnTot ingetrokken : Option Dag) (d : Dag) : Bool := (match termijnTot with
  | none => !bedrijfsruimte
  | some t => decide (t < d)) && !alleenProceskosten termijnTot ingetrokken

/-- Art. 7:275 lid 2: het verloop nadat de verhuurder zijn opzegging op tijd introk: alsof er niet is opgezegd. -/
@[artikel "7:275" 2]
def Woonverloop.naIntrekking (w : Woonverloop) (termijnTot ingetrokken : Option Dag) : Woonverloop := if alleenProceskosten termijnTot ingetrokken then { w with opzegging := none, gevorderd := none } else w

/-- **De rechter mag een winkelverhuurder niet met een bedrag overvallen, een woningverhuurder wel** (art. 7:297 lid 2 en 7:275 lid 2). Wie zijn opzegging op tijd intrekt, moet voor een woning helemaal opnieuw beginnen. -/
theorem art7_275_lid2_voornemen (t d : Dag) (w : Woonverloop) : verhuiskostenVaststellen true none none d = false ∧ verhuiskostenVaststellen false none none d = true ∧ verhuiskostenVaststellen true (some t) none (t + 1) = true ∧ verhuiskostenVaststellen false (some t) none t = false ∧
    verhuiskostenVaststellen true (some t) (some t) (t + 1) = false ∧ (w.naIntrekking (some t) (some t)).kanVorderen d = false ∧ (w.naIntrekking (some t) (some t)).gevorderd = none ∧ (w.naIntrekking (some t) (some (t + 1))) = w ∧ (w.naIntrekking none (some t)) = w := by
  simp [verhuiskostenVaststellen, alleenProceskosten, Woonverloop.naIntrekking, Woonverloop.kanVorderen, Nat.not_succ_le_self]

/-- **Wie voor sloop of renovatie eruit moet, krijgt een vast bedrag; wie voor de verhuurder zelf plaatsmaakt, alleen als de rechter het zegt.** Op een ligplaats krijgt de bewoner het minimum bij opzegging wel, maar bij een renovatie met behoud van de huur niet. -/
theorem art7_275_sloop (t m : Nat) : let r : Huurgrond := .eigenGebruik { gebruik := .renovatie false, dringendNodig := true, passendeWoonruimte := true }; let z : Huurgrond := .eigenGebruik { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true }
    r.minimumbijdrage voorbeeldHuis 750000 0 = 7500 ∧ r.minimumbijdrage voorbeeldHuis 750000 2000 = 5500 ∧ z.minimumbijdrage voorbeeldHuis m 0 = 0 ∧ z.tegemoetkomingMogelijk = true ∧ r.minimumbijdrage voorbeeldKamer m 0 = 0 ∧ (Huurgrond.omgevingsplan true true).minimumbijdrage .ligplaats 750000 0 = 7500 ∧
    art7_220_minimum .ligplaats true 750000 0 = 0 ∧ (Huurgrond.slechtHuurderschap {}).tegemoetkomingMogelijk = false ∧ (Huurgrond.slechtHuurderschap {}).minimumbijdrage voorbeeldHuis m 0 = 0 ∧ alleenProceskosten (some t) (some t) = true ∧ alleenProceskosten (some t) (some (t + 1)) = false ∧ alleenProceskosten (some t) none = false := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, by decide, by decide, rfl, rfl, ?_, ?_, rfl⟩ <;> simp [alleenProceskosten, Nat.not_succ_le_self]

/-! ## Een smoes (art. 7:276 en 7:299) -/

/-- Hoe het na de opzegging tot een einde kwam (art. 7:276 lid 1 en 7:299 lid 1). -/
@[artikel "7:276" 1, artikel "7:299" 1]
inductive Eindewijze where
  /-- De rechter wees de vordering tot beëindiging toe. -/
  | toegewezen
  /-- De huurder stemde met de beëindiging in. -/
  | ingestemd
  /-- Bijvoorbeeld doordat de huurder zelf opzegde. -/
  | anders
  deriving DecidableEq, Repr

/-- De verhuurder kreeg de huurder eruit om er zelf in te gaan of om te verkopen (art. 7:276 en 7:299). Of de opzegging op zo'n grond steunde, staat in `art7_276_vergoeding` en `Bedrijfssmoes`. -/
@[artikel "7:276" 1, artikel "7:276" 2, artikel "7:299" 1, artikel "7:299" 2]
structure Voorgenomengebruik where
  wijze : Eindewijze := .toegewezen
  einde : Dag
  /-- De dag waarop het voornemen werd uitgevoerd. Bij woonruimte: de verhuurder nam haar duurzaam in gebruik of zette haar te koop. Bij bedrijfsruimte: iemand uit de kring van art. 7:296 lid 1 onder b nam haar duurzaam in gebruik (`Bedrijfssmoes`). -/
  uitgevoerd : Option Dag := none
  /-- Hij bewijst dat hij het echt van plan was (`some true`), of de huurder bewijst van niet (`some false`). -/
  bewijs : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:276 lid 1 en 2 en 7:299 lid 1 en 2: moet de verhuurder op dag `d` schade vergoeden? Deed hij binnen een jaar na het einde niets, dan wordt aangenomen dat hij het niet van plan was. Dat vermoeden is er pas als het jaar om is. Daarvoor kan de huurder wel al slagen, maar dan moet hij bewijzen dat de wil ontbrak: lid 1 stelt daarvoor geen termijn. -/
@[artikel "7:276" 1, artikel "7:276" 2, artikel "7:299" 1, artikel "7:299" 2]
def Voorgenomengebruik.schadeplichtig (v : Voorgenomengebruik) (d : Dag) : Bool := let jaar := termijnEinde v.einde 1; v.wijze != .anders && !v.bewijs.getD (decide (d ≤ jaar) || v.uitgevoerd.any (· ≤ jaar))

/-- Wie schadevergoeding kan vragen (art. 7:276 lid 5 en 7:299 lid 1). -/
@[artikel "7:276" 5, artikel "7:299" 1]
inductive Gedupeerde where
  | huurder
  /-- `bevoegdelijk`: de huurder mocht aan hem onderverhuren. `mochtBlijven`: hij kon op grond van art. 7:269 de huur met de hoofdverhuurder voortzetten; dat geldt alleen bij woonruimte. -/
  | onderhuurder (bevoegdelijk mochtBlijven : Bool)
  deriving DecidableEq, Repr

@[artikel "7:276" 5, artikel "7:299" 1]
def Gedupeerde.gerechtigd : Gedupeerde → Bool
  | .huurder => true
  | .onderhuurder bevoegdelijk blijven => bevoegdelijk || blijven

/-- Art. 7:276 lid 1, 3 en 4 en 7:299 lid 1, 3 en 4: wat hij op dag `d` kan vorderen: de schade, en ten minste het bedrag dat de rechter bij de toewijzing al bepaalde (`vooraf`). Stemde de huurder in, dan was er geen toewijzing en dus ook geen bedrag vooraf. Na vijf jaar vervalt het. -/
@[artikel "7:276" 3, artikel "7:276" 4, artikel "7:299" 3, artikel "7:299" 4]
def Voorgenomengebruik.vergoeding (v : Voorgenomengebruik) (wie : Gedupeerde) (schade vooraf : Nat) (d : Dag) : Nat := if v.schadeplichtig d && wie.gerechtigd && decide (d ≤ termijnEinde v.einde 5) then max schade (if v.wijze == .toegewezen then vooraf else 0) else 0

/-- Art. 7:276 lid 1: is dit een grond waarop een smoes geld kost? Eigen gebruik (onder c) en verkoop na een huwelijk (onder h). Wat onder c niet onder eigen gebruik valt, telt ook hier niet: vervreemding ("niet daaronder begrepen") en renovatie die ook met de huurder erin kan (art. 7:274 lid 3). Het gaat om wat de verhuurder in de opzegging schreef: beweerde hij dat de renovatie
niet met de huurder erin kon, dan is dat de grond (`.renovatie false`), ook als het niet waar was. -/
@[artikel "7:276" 1, artikel "7:274" 1, artikel "7:274" 3]
def Huurgrond.voornemen : Huurgrond → Bool
  | .eigenGebruik e => match e.gebruik with
    | .vervreemding | .renovatie true => false
    | _ => true
  | .verkoop _ => true
  | _ => false

/-- Art. 7:276 met 7:232 lid 3: wat de huurder van woonruimte of zijn onderhuurder op dag `d` kan vorderen. `opgezegd`: de dag van de opzegging op grond `g`. Voor een opzegging in de proeftijd van een hospita geldt art. 7:276 niet; de dag van de opzegging beslist, met dezelfde leeskeuze als bij `Woonverloop.kanVorderen`. -/
@[artikel "7:276" 1, artikel "7:276" 3, artikel "7:276" 5, artikel "7:232" 3]
def art7_276_vergoeding (h : Woonhuur) (g : Huurgrond) (opgezegd : Dag) (v : Voorgenomengebruik) (wie : Gedupeerde) (schade vooraf : Nat) (d : Dag) : Nat := if h.geldt .beslissingRechter opgezegd && g.voornemen then v.vergoeding wie schade vooraf d else 0

/-- **Staat het huis een jaar later nog leeg, dan moet de verhuurder uitleggen waarom.** Lukt dat niet, dan betaalt hij de schade van de huurder, tot vijf jaar na het einde. Trok hij er na elf maanden in, dan moet de huurder bewijzen dat het een smoes was. Stemde de huurder in en heeft hij geen schade, dan krijgt hij niets. -/
theorem art7_276_leeg : let e := Datum.nr ⟨2026, 3, 1⟩; let v : Voorgenomengebruik := { einde := e }; let na := Datum.nr ⟨2027, 3, 2⟩
    v.schadeplichtig na = true ∧ Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some (Datum.nr ⟨2027, 3, 1⟩) } na = false ∧ Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some (Datum.nr ⟨2027, 3, 2⟩) } na = true ∧ Voorgenomengebruik.schadeplichtig { v with bewijs := some true } na = false ∧
    Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some e, bewijs := some false } na = true ∧ Voorgenomengebruik.schadeplichtig { v with wijze := .anders } na = false ∧ Voorgenomengebruik.schadeplichtig { v with wijze := .ingestemd } na = true ∧ v.vergoeding .huurder 500000 200000 (Datum.nr ⟨2031, 3, 1⟩) = 500000 ∧ v.vergoeding .huurder 500000 200000 (Datum.nr ⟨2031, 3, 2⟩) = 0 ∧
    v.vergoeding .huurder 100000 200000 na = 200000 ∧ v.vergoeding (.onderhuurder false false) 500000 0 na = 0 ∧ v.vergoeding (.onderhuurder false true) 500000 0 na = 500000 ∧ v.vergoeding (.onderhuurder true false) 500000 0 na = 500000 ∧
    Voorgenomengebruik.vergoeding { v with wijze := .ingestemd } .huurder 0 200000 na = 0 := by decide +kernel

/-- **Een maand na het vertrek hoeft de verhuurder nog niets uit te leggen** (art. 7:276 lid 2). Einde op 1 maart 2026 en nog niets gebeurd: op 1 april, en tot en met 1 maart 2027, is er geen vermoeden. Kan de huurder zelf bewijzen dat het een smoes was, dan krijgt hij zijn schade wel meteen (lid 1). -/
theorem art7_276_voorHetJaar : let e := Datum.nr ⟨2026, 3, 1⟩; let v : Voorgenomengebruik := { einde := e }; let april := Datum.nr ⟨2026, 4, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩; let bewezen := { v with bewijs := some false }
    v.vergoeding .huurder 500000 200000 april = 0 ∧ v.vergoeding .huurder 500000 200000 jaar = 0 ∧ v.vergoeding .huurder 500000 200000 (jaar + 1) = 500000 ∧ bewezen.vergoeding .huurder 500000 200000 april = 500000 ∧
    ({ v with bewijs := some true } : Voorgenomengebruik).vergoeding .huurder 500000 200000 (jaar + 1) = 0 := by decide +kernel

/-- **Eindigde de huur op 28 februari 2027, dan is 29 februari 2028 nog binnen het jaar**, en 29 februari 2032 nog binnen de vijf jaar voor de schadevergoeding (art. 7:276 lid 2 en 4): beide termijnen beginnen op 1 maart. -/
theorem art7_276_schrikkeldag : let e := Datum.nr ⟨2027, 2, 28⟩; let v : Voorgenomengebruik := { einde := e }; let s := Datum.nr ⟨2028, 2, 29⟩; let vijf := Datum.nr ⟨2032, 2, 29⟩
    Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some s } (s + 1) = false ∧ Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some (s + 1) } (s + 1) = true ∧ v.vergoeding .huurder 500000 0 vijf = 500000 ∧ v.vergoeding .huurder 500000 0 (vijf + 1) = 0 := by decide +kernel

/-- **Een smoes kost alleen geld bij eigen gebruik en verkoop, en alleen bij wie huurbescherming had** (art. 7:276 lid 1 en 7:232 lid 3). Wie instemde, heeft geen bedrag dat de rechter vooraf bepaalde (lid 3), maar wel recht op zijn schade. Wie "leeg verkopen" als eigen gebruik opgaf, of een renovatie die met de huurder erin kon, noemde geen eigen gebruik in de zin van art. 7:274. -/
theorem art7_276_grond : let e : Eigengebruikvordering := { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true }; let k : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := 0, bedongenTot := none, getrouwd := none }; let i := Datum.nr ⟨2026, 1, 1⟩; let huis : Woonhuur := { object := voorbeeldHuis, ingegaan := i }; let kamer : Woonhuur := { object := voorbeeldKamer, ingegaan := i, bijVerhuurderInHuis := true }; let op := Datum.nr ⟨2026, 3, 10⟩
    let v : Voorgenomengebruik := { einde := Datum.nr ⟨2026, 7, 1⟩ }; let krijgt (h : Woonhuur) (g : Huurgrond) (op : Dag) (v : Voorgenomengebruik) := art7_276_vergoeding h g op v .huurder 100000 200000 (Datum.nr ⟨2027, 7, 2⟩)
    krijgt huis (.eigenGebruik e) op v = 200000 ∧ krijgt huis (.verkoop k) op v = 200000 ∧ krijgt huis (.eigenGebruik e) op { v with wijze := .ingestemd } = 100000 ∧ krijgt huis (.omgevingsplan true true) op v = 0 ∧ krijgt huis (.slechtHuurderschap {}) op v = 0 ∧
    krijgt huis (.eigenGebruik { e with gebruik := .vervreemding }) op { v with wijze := .ingestemd } = 0 ∧ krijgt huis (.eigenGebruik { e with gebruik := .renovatie true }) op v = 0 ∧ krijgt huis (.eigenGebruik { e with gebruik := .renovatie false }) op v = 200000 ∧
    krijgt kamer (.eigenGebruik e) op v = 0 ∧ krijgt kamer (.eigenGebruik e) (Datum.nr ⟨2026, 10, 1⟩) v = 200000 ∧ krijgt { huis with naarAardKort := true } (.eigenGebruik e) op v = 0 := by decide +kernel

/-! ## Onderhuurders, onbewoonbaarheid en bestemming (art. 7:278, 7:279 en 7:281) -/

/-- Art. 7:278 lid 1 en 7:306 lid 1: tot welke dag de onderhuur loopt als de hoofdverhuurder ontruiming kreeg; `none`: de onderhuurder zet voort met de hoofdverhuurder. -/
@[artikel "7:278" 1, artikel "7:306" 1]
def onderhuurTot (voortzetting : Option Onderhuur) (ontruiming : Dag) : Option Dag := if voortzetting.any (·.voortgezet) then none else some ontruiming

/-- Hoe de hoofdhuurder met zijn onderhuurder omging (art. 7:278 lid 2 en 7:306 lid 2). -/
@[artikel "7:278" 2, artikel "7:306" 2]
structure Hoofdhuurderszorg where
  /-- Hij waakte bij de beëindiging en het tijdstip van ontruiming genoeg voor de belangen van de onderhuurder. -/
  belangenBewaakt : Bool := true
  /-- Alleen bij bedrijfsruimte: hij lichtte de onderhuurder juist voor over de duur van de hoofdhuur. -/
  duurJuistGemeld : Bool := true
  deriving DecidableEq, Repr

@[artikel "7:278" 2, artikel "7:306" 2]
def Hoofdhuurderszorg.schadevergoeding (z : Hoofdhuurderszorg) (bedrijfsruimte : Bool) (schade : Nat) : Nat := if !z.belangenBewaakt || (bedrijfsruimte && !z.duurJuistGemeld) then schade else 0

/-- Art. 7:278 lid 3 en 7:306 lid 3: mag de hoofdhuurder de onderhuurder in het geding roepen? -/
@[artikel "7:278" 3, artikel "7:306" 3]
def magOnderhuurderOproepen (doorHoofdverhuurder raaktOnderhuurder : Bool) : Bool := doorHoofdverhuurder && raaktOnderhuurder

/-- **De onderhuurder van een kamer gaat tegelijk met de huurder de deur uit**, en kan de schade op hem verhalen als die hem in de steek liet. Een onderhuurder van een winkel ook als hij niet hoorde hoe kort de hoofdhuur nog liep. -/
theorem art7_278_kamer (d s : Nat) : onderhuurTot (some { object := voorbeeldKamer }) d = some d ∧ onderhuurTot (some {}) d = none ∧ onderhuurTot none d = some d ∧ ({ belangenBewaakt := false } : Hoofdhuurderszorg).schadevergoeding false s = s ∧
    ({ duurJuistGemeld := false } : Hoofdhuurderszorg).schadevergoeding false s = 0 ∧ ({ duurJuistGemeld := false } : Hoofdhuurderszorg).schadevergoeding true s = s ∧ ({} : Hoofdhuurderszorg).schadevergoeding true s = 0 ∧ magOnderhuurderOproepen true true = true ∧
    magOnderhuurderOproepen true false = false ∧ magOnderhuurderOproepen false true = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7:279 lid 1 en 2: mag de huurder van woonruimte de huur buiten de rechter om ontbinden (art. 6:267)? Als een gebrek, of het werk om het te verhelpen, het nodige deel onbewoonbaar maakt, of als wonen er gevaarlijk is. -/
@[artikel "7:279" 1, artikel "7:279" 2]
def art7_279_ontbinden (g : Huurgebrek) (nodigDeelOnbewoonbaar gevaarlijk : Bool) : Bool := (g.isGebrek && nodigDeelOnbewoonbaar) || gevaarlijk

/-- **Bij asbest of een ingestort plafond kan de huurder meteen weg, de verhuurder niet.** Art. 7:210 geeft dat recht aan allebei, maar alleen als herstel niet hoeft; art. 7:279 alleen aan de huurder, ook als de verhuurder wil herstellen. -/
theorem art7_279_plafond (g : Huurgebrek) : art7_279_ontbinden {} true false = true ∧ ({} : Huurgebrek).beidenOntbinden true = false ∧ art7_279_ontbinden {} false false = false ∧ art7_279_ontbinden g false true = true ∧ art7_279_ontbinden { aanHuurderToeTeRekenen := true } true false = false := by
  refine ⟨by decide, by decide, by decide, by simp [art7_279_ontbinden], by decide⟩

/-- De verhuurder wil een functie uit het omgevingsplan verwezenlijken en vordert daarom ontbinding (art. 7:281 en 7:310). -/
@[artikel "7:281" 1, artikel "7:310" 1]
structure Functiewijziging where
  /-- Hij werd verhuurder door overgang van de huur (art. 7:226). -/
  overgang : Huurhandeling
  door : Vervreemder := .verhuurder
  functieToegedeeld : Bool := true
  wilVerwezenlijken : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:281 lid 1 en 7:310 lid 1: moet de rechter ontbinden? Alleen voor een nieuwe verhuurder; de oude moet opzeggen (art. 7:274 lid 1 onder e). -/
@[artikel "7:281" 1, artikel "7:310" 1]
def Functiewijziging.ontbinden (f : Functiewijziging) : Bool := f.overgang.huurGaatOver f.door && f.functieToegedeeld && f.wilVerwezenlijken

/-- Art. 7:281 lid 2: wat de huurder, of een onderhuurder die er bevoegd zat of op grond van art. 7:269 had mogen blijven, na de ontbinding krijgt. Zonder ontbinding op deze grond niets, en ook niet als art. 7:281 door de proeftijd van een hospita niet geldt (art. 7:232 lid 3). Het bedrag: de schade, maar ten minste twee jaar huur als de huur nog een jaar of langer had geduurd, en anders een jaar huur. `zouEindigen`: de dag waarop de huur zonder ontbinding was geëindigd; `doorVerandering`: schade door veranderingen die kennelijk zijn gemaakt om meer te krijgen, telt niet. -/
@[artikel "7:281" 2, artikel "7:232" 3]
def art7_281_schadeloos (h : Woonhuur) (f : Functiewijziging) (wie : Gedupeerde) (jaarhuur : Nat) (ontbonden zouEindigen : Dag) (schade doorVerandering : Nat) : Nat :=
  if f.ontbinden && h.geldt .andereFunctie ontbonden && wie.gerechtigd then max (schade - doorVerandering) (if jarenLater ontbonden 1 ≤ zouEindigen then 2 * jaarhuur else jaarhuur) else 0

/-- **Koopt de gemeente het huis voor een nieuwe weg, dan krijgt de huurder minstens een jaar huur, en meestal twee.** Een serre die hij er snel aan bouwde, telt niet mee. De verkoper zelf kan dit artikel niet gebruiken. -/
theorem art7_281_weg (j s : Nat) (o z : Dag) : let d := Datum.nr ⟨2026, 3, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩; let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let f : Functiewijziging := { overgang := .overdracht }
    f.ontbinden = true ∧ ({ f with door := .ander } : Functiewijziging).ontbinden = false ∧ ({ f with functieToegedeeld := false } : Functiewijziging).ontbinden = false ∧ ({ f with wilVerwezenlijken := false } : Functiewijziging).ontbinden = false ∧
    art7_281_schadeloos h f .huurder 900000 d jaar 0 0 = 1800000 ∧ art7_281_schadeloos h f .huurder 900000 d (jaar - 1) 0 0 = 900000 ∧ art7_281_schadeloos h f .huurder 900000 d jaar 2500000 400000 = 2100000 ∧ j ≤ art7_281_schadeloos h f .huurder j o z s s := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h1 : ({ object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ } : Woonhuur).geldt .andereFunctie o = true := rfl
  simp only [art7_281_schadeloos, h1]; split
  · split <;> omega
  · rename_i hn; exact absurd rfl hn

/-- **Wie zonder toestemming een kamer onderhuurde, krijgt niets als het huis voor een weg moet wijken; wie bevoegd onderhuurde of had mogen blijven, wel** (art. 7:281 lid 2, eerste zin). Zonder ontbinding krijgt niemand iets, en een kamerhuurder in de proeftijd bij een hospita ook niet. -/
theorem art7_281_lid2_wie : let d := Datum.nr ⟨2026, 3, 1⟩; let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2026, 1, 1⟩ }; let f : Functiewijziging := { overgang := .overdracht }; let krijgt (h : Woonhuur) (f : Functiewijziging) (wie : Gedupeerde) := art7_281_schadeloos h f wie 900000 d d 1000000 0
    krijgt h f (.onderhuurder true false) = 1000000 ∧ krijgt h f (.onderhuurder false true) = 1000000 ∧ krijgt h f (.onderhuurder false false) = 0 ∧ krijgt h { f with door := .ander } .huurder = 0 ∧ krijgt { h with object := voorbeeldKamer, bijVerhuurderInHuis := true } f .huurder = 0 ∧
    krijgt { h with object := voorbeeldKamer } f .huurder = 1000000 := by decide +kernel

/-- Art. 7:282: van art. 7:272–7:281 kan niet ten nadele van de huurder of onderhuurder worden afgeweken. Art. 7:271 is zwaarder: daar is een afwijkend beding nietig (lid 8). -/
@[artikel "7:282"]
def art7_282_dwang : Huurdwang := .halfdwingend

/-- **Vooraf tekenen dat je zonder rechter vertrekt, bindt je niet.** De afspraak "de huur eindigt vanzelf" is zelfs nietig; samen besluiten om te stoppen kan pas als de huur is ingegaan. -/
theorem art7_282_vooraf (o : Woonopzegging) : art7_282_dwang.beding true = .vernietigbaar ∧ art7_282_dwang.beding false = .geldig ∧ Eindebeding.zonderOpzegging.geldigheid o = .nietig := ⟨by decide, by decide, rfl⟩

/-! ## Grensdagen -/

/-- Loopt de tijdelijke huur af op 30 december 2026, dan is schrijven op 30 september en op 30 november allebei nog goed. -/
theorem art7_271_schrijfdagen : let t : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 12, 30⟩, categorie := true }
    Tijdelijkehuur.opTijdAangekondigd { t with aangekondigd := some (Datum.nr ⟨2026, 9, 30⟩) } = true ∧ Tijdelijkehuur.opTijdAangekondigd { t with aangekondigd := some (Datum.nr ⟨2026, 9, 29⟩) } = false ∧
    Tijdelijkehuur.opTijdAangekondigd { t with aangekondigd := some (Datum.nr ⟨2026, 11, 30⟩) } = true := by decide +kernel

/-- Opzeggen op 1 april tegen 1 mei is precies op tijd. Loopt een bepaalde tijd tot en met een betaaldag, dan werkt de opzegging pas tegen de volgende. -/
theorem art7_271_preciesEenMaand : let o : Woonopzegging := { door := .huurder, op := Datum.nr ⟨2026, 4, 1⟩, tegen := Datum.nr ⟨2026, 5, 1⟩, betaaldagen := betaaldagen2026 }
    o.volgensRegels { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ } = true ∧ o.werktTegen { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ } = some (Datum.nr ⟨2026, 5, 1⟩) ∧ Woonopzegging.werktTegen { o with bepaaldeTijd := some { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 10, 1⟩ } } { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ } = some (Datum.nr ⟨2026, 11, 1⟩) := by decide +kernel

/-- **De laatste dag telt nog mee.** Bij een einde in overleg loopt de huur tot en met die dag. Wordt de uitspraak op de ontruimingsdag onherroepelijk, dan is het die dag voorbij. Is er geen betaaldag waartegen de opzegging kan werken, dan loopt de huur door. -/
theorem art7_272_laatsteDag : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let mei := Datum.nr ⟨2026, 5, 31⟩; let u := Datum.nr ⟨2027, 5, 1⟩
    ({ huur := h, samenBeeindigd := some (mei - 30, mei) } : Woonverloop).loopt mei = true ∧ ({ huur := h, samenBeeindigd := some (mei - 30, mei) } : Woonverloop).loopt (mei + 1) = false ∧ ({ huur := h, opzegging := some o, beslissing := some (u, .toegewezen u) } : Woonverloop).loopt u = false ∧
    ({ huur := h, opzegging := some { o with door := .huurder, betaaldagen := [] } } : Woonverloop).loopt u = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
