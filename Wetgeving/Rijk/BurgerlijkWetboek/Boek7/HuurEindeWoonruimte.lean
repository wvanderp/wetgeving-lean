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
def Tijdelijkehuur.echtTijdelijk (t : Tijdelijkehuur) : Bool := t.categorie && decide (t.einde < jarenLater t.begin_ 2)

/-- Art. 7:271 lid 2: kwam de aankondiging op tijd: niet eerder dan drie maanden en uiterlijk een maand voor de afloop? -/
@[artikel "7:271" 2]
def Tijdelijkehuur.opTijdAangekondigd (t : Tijdelijkehuur) : Bool := t.aangekondigd.any fun a => decide (t.einde ≤ maandenLater a 3) && decide (maandenLater a 1 ≤ t.einde)

/-- Art. 7:271 lid 1 en 2: wat er na de afgesproken tijd gebeurt. Alleen een echt tijdelijke huur met een tijdige aankondiging loopt af; elke andere loopt door. -/
@[artikel "7:271" 1, artikel "7:271" 2]
def Tijdelijkehuur.duur (t : Tijdelijkehuur) : Huurduur := if t.echtTijdelijk && t.opTijdAangekondigd && !t.opvolgend then .bepaald t.einde else .onbepaald

/-- **Een contract voor een jaar stopt niet vanzelf**, behalve voor aangewezen groepen zoals studenten van ver, en dan alleen als de verhuurder op tijd schrijft. Afgelopen op 31 december 2026: de brief moet tussen 30 september en 30 november komen. -/
theorem art7_271_jaarcontract : let t : Tijdelijkehuur := { begin_ := Datum.nr ⟨2026, 1, 1⟩, einde := Datum.nr ⟨2026, 12, 31⟩, categorie := true, aangekondigd := some (Datum.nr ⟨2026, 11, 30⟩) }
    t.duur = .bepaald t.einde ∧ Tijdelijkehuur.duur { t with categorie := false } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := none } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 12, 1⟩) } = .onbepaald ∧
    Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 9, 30⟩) } = .onbepaald ∧ Tijdelijkehuur.duur { t with aangekondigd := some (Datum.nr ⟨2026, 10, 1⟩) } = .bepaald t.einde ∧ Tijdelijkehuur.duur { t with opvolgend := true } = .onbepaald ∧
    Tijdelijkehuur.echtTijdelijk { t with einde := Datum.nr ⟨2027, 12, 31⟩ } = true ∧ Tijdelijkehuur.echtTijdelijk { t with einde := Datum.nr ⟨2028, 1, 1⟩ } = false := by decide +kernel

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

/-- Art. 7:271 lid 9: kan de maatregel over de categorieën op dag `d` worden voorgedragen? Vier weken na de overlegging aan beide Kamers, tenzij een Kamer of een vijfde van haar leden intussen een wet wil. -/
@[artikel "7:271" 9]
def art7_271_voordracht (overgelegd : Dag) (wensen : List Kamerwens) (d : Dag) : Bool :=
  let vier := huurtermijnEinde overgelegd (.weken 4)
  decide (vier < d) && !wensen.any fun w => decide (w.op ≤ vier) && (w.doorKamer || decide (w.grondwettelijkAantal ≤ 5 * w.leden))

/-- **Dertig Tweede Kamerleden kunnen afdwingen dat de wetgever zelf beslist wie tijdelijk mag huren**; negenentwintig niet, en na vier weken ook niet meer. -/
theorem art7_271_lid9_dertig : let o := Datum.nr ⟨2026, 3, 2⟩; let w (n : Nat) (d : Dag) : Kamerwens := { leden := n, grondwettelijkAantal := 150, op := d }
    art7_271_voordracht o [] (o + 29) = true ∧ art7_271_voordracht o [] (o + 28) = false ∧ art7_271_voordracht o [w 30 (o + 28)] (o + 60) = false ∧ art7_271_voordracht o [w 29 o] (o + 60) = true ∧ art7_271_voordracht o [w 30 (o + 29)] (o + 60) = true ∧
    art7_271_voordracht o [{ doorKamer := true, grondwettelijkAantal := 75, op := o }] (o + 60) = false := by decide +kernel

/-! ## De opzegging (art. 7:271 lid 3–8 en 10) -/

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
  /-- Lid 1: de laatste dag van een afgesproken bepaalde tijd. -/
  bepaaldeTijdTot : Option Dag := none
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

/-- Art. 7:271 lid 1, 3, 4 en 6: is de opzegging helemaal volgens de regels? -/
@[artikel "7:271" 1, artikel "7:271" 3, artikel "7:271" 4, artikel "7:271" 6]
def volgensRegels (o : Woonopzegging) : Bool :=
  o.betaaldagen.contains o.tegen && o.bepaaldeTijdTot.all (· < o.tegen) && o.exploitOfAangetekend && (!o.partnerMedehuurder || o.aanBeiden) && decide (maandenLater o.op o.termijn ≤ o.tegen)

/-- Art. 7:271 lid 7: de dag waartegen de opzegging werkt. Een verkeerde dag of een te korte termijn maakt haar niet ongeldig: zij geldt tegen de eerste goede dag. Dat zegt het lid ook van een opzegging die niet aangetekend was. Het noemt lid 3 niet;
leeskeuze: voor een huur voor onbepaalde tijd geldt hetzelfde. -/
@[artikel "7:271" 7]
def werktTegen (o : Woonopzegging) : Option Dag := o.betaaldagen.find? fun b => decide (o.tegen ≤ b) && decide (maandenLater o.op o.termijn ≤ b) && o.bepaaldeTijdTot.all (· < b)

/-- Art. 7:271 lid 5: vroeg de verhuurder de huurder om binnen zes weken te antwoorden? Tot en met die dag moet hij wachten voordat hij naar de rechter kan (art. 7:272 lid 2). -/
@[artikel "7:271" 5, artikel "7:272" 2]
def antwoordUiterlijk (o : Woonopzegging) : Dag := huurtermijnEinde o.op (.weken 6)

end Woonopzegging

/-- Eerste dag van de maanden april tot en met december 2026. -/
def betaaldagen2026 : List Dag := (List.range 9).map fun n => Datum.nr ⟨2026, 4 + n, 1⟩

/-- **De huurder kan met een maand weg, de verhuurder heeft er minstens drie nodig, en zes na drie jaar wonen.** Wie de huur per kwartaal betaalt, heeft een opzegtermijn van drie maanden, en per jaar ook. -/
theorem art7_271_termijnen : let o : Woonopzegging := { door := .huurder, op := 0, tegen := 0, betaaldagen := [] }; let v := { o with door := .verhuurder }
    o.termijn = 1 ∧ Woonopzegging.termijn { o with betaalperiode := 0 } = 1 ∧ Woonopzegging.termijn { o with betaalperiode := 3 } = 3 ∧ Woonopzegging.termijn { o with betaalperiode := 12 } = 3 ∧ Woonopzegging.termijn v = 3 ∧ Woonopzegging.termijn { v with jarenInGebruik := 1 } = 4 ∧
    Woonopzegging.termijn { v with jarenInGebruik := 3 } = 6 ∧ Woonopzegging.termijn { v with jarenInGebruik := 20 } = 6 := by decide

/-- **Op 10 maart opgezegd "per 1 april": dat werkt dan pas tegen 1 mei.** De opzegging is niet voor niets geweest. Midden in de maand vertrekken kan ook niet; de huur loopt tot de volgende betaaldag. -/
theorem art7_271_lid7_eenMaand : let o : Woonopzegging := { door := .huurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 4, 1⟩, betaaldagen := betaaldagen2026 }
    o.volgensRegels = false ∧ o.werktTegen = some (Datum.nr ⟨2026, 5, 1⟩) ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩ } = true ∧ Woonopzegging.werktTegen { o with op := Datum.nr ⟨2026, 3, 1⟩ } = some (Datum.nr ⟨2026, 4, 1⟩) ∧
    Woonopzegging.werktTegen { o with tegen := Datum.nr ⟨2026, 6, 15⟩ } = some (Datum.nr ⟨2026, 7, 1⟩) ∧ Woonopzegging.werktTegen { o with door := .verhuurder, jarenInGebruik := 2 } = some (Datum.nr ⟨2026, 9, 1⟩) ∧
    Woonopzegging.werktTegen { o with bepaaldeTijdTot := some (Datum.nr ⟨2026, 9, 30⟩) } = some (Datum.nr ⟨2026, 10, 1⟩) ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, exploitOfAangetekend := false } = false ∧
    Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, partnerMedehuurder := true } = false ∧ Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, partnerMedehuurder := true, aanBeiden := true } = true ∧
    Woonopzegging.volgensRegels { o with tegen := Datum.nr ⟨2026, 5, 1⟩, bepaaldeTijdTot := some (Datum.nr ⟨2026, 5, 1⟩) } = false := by decide +kernel

/-- **Naar de letter werkt zelfs een opzegging per app**: art. 7:271 lid 7 noemt ook strijd met lid 4, over de aangetekende brief. Alleen het ontbreken van een grond maakt de opzegging van de verhuurder echt waardeloos. -/
theorem art7_271_lid7_vorm (o : Woonopzegging) (b p a : Bool) : ({ o with exploitOfAangetekend := b, partnerMedehuurder := p, aanBeiden := a } : Woonopzegging).werktTegen = o.werktTegen := rfl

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
  /-- Lid 10: de laatste dag volgens een beëindiging met wederzijds goedvinden, afgesproken nadat de huur was ingegaan. -/
  samenBeeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:272 lid 2: kan de verhuurder op dag `d` de rechter vragen het einde vast te stellen? Pas als hij zes weken na de opzegging geen schriftelijke toestemming heeft. -/
@[artikel "7:272" 2]
def Woonverloop.kanVorderen (w : Woonverloop) (d : Dag) : Bool := w.opzegging.any fun o => o.door == .verhuurder && !o.nietig w.huur && decide (o.antwoordUiterlijk < d) && !w.toegestemd.any (· ≤ d)

/-- Art. 7:271 lid 10, 7:272 lid 1 en 7:273 lid 2 en 3: loopt de huur op dag `d` nog? Zegt de huurder op of stemt hij toe, dan eindigt zij tegen de opgezegde dag. Anders loopt zij door tot onherroepelijk is beslist, en daarna volgens die beslissing.
Tijdens de proeftijd van een hospita geldt art. 7:272 niet en eindigt zij gewoon. -/
@[artikel "7:271" 10, artikel "7:272" 1, artikel "7:273" 2, artikel "7:273" 3]
def Woonverloop.loopt (w : Woonverloop) (d : Dag) : Bool :=
  w.samenBeeindigd.all (d ≤ ·) && match w.opzegging with
    | none => true
    | some o => o.nietig w.huur || o.werktTegen.all fun t => decide (d < t) ||
        (o.door == .verhuurder && w.toegestemd.isNone && w.huur.geldt .beslissingRechter o.op && match w.beslissing with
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
    Woonverloop.loopt { w with huur := { h with object := voorbeeldKamer, bijVerhuurderInHuis := true, ingegaan := Datum.nr ⟨2026, 1, 1⟩ } } okt = false ∧ Woonverloop.loopt { w with samenBeeindigd := some (Datum.nr ⟨2026, 5, 31⟩) } (Datum.nr ⟨2026, 6, 1⟩) = false := by decide +kernel

/-- **De verhuurder moet zes weken op antwoord wachten.** Opgezegd op 10 maart 2026: vanaf 22 april kan hij naar de rechter, tenzij de huurder al toestemde of de opzegging nietig is. -/
theorem art7_272_zesWeken : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let w : Woonverloop := { huur := h, opzegging := some o }; let april := Datum.nr ⟨2026, 4, 22⟩
    w.kanVorderen april = true ∧ w.kanVorderen (april - 1) = false ∧ Woonverloop.kanVorderen { w with toegestemd := some april } april = false ∧ Woonverloop.kanVorderen { w with opzegging := some { o with gronden := [] } } april = false ∧ Woonverloop.kanVorderen { w with opzegging := some { o with door := .huurder } } april = false := by decide +kernel

/-- Zonder opzegging valt er niets te vorderen. -/
theorem art7_272_zonderOpzegging (h : Woonhuur) (d : Dag) : ({ huur := h } : Woonverloop).kanVorderen d = false ∧ ({ huur := h } : Woonverloop).loopt d = true := ⟨rfl, rfl⟩

/-- Art. 7:273 lid 1: kan de rechter toewijzen? Hij kijkt alleen naar de gronden die in de opzegging staan. -/
@[artikel "7:273" 1]
def Woonopzegging.toewijsbaar (o : Woonopzegging) (v : Verhuurobject) (d : Dag) : Bool := o.gronden.any (·.toewijsbaar v o.op o.tegen d)

/-- **Wie "eigen gebruik" schrijft, kan bij de rechter niet alsnog over de overlast beginnen.** Zonder goede grond in de brief wint hij niet, wat er verder ook speelt. -/
theorem art7_273_andereGrond (o : Woonopzegging) (v : Verhuurobject) (d : Dag) (h : o.gronden = [.eigenGebruik { gebruik := .zelf true, dringendNodig := false, passendeWoonruimte := true }]) : o.toewijsbaar v d = false ∧
    ({ o with gronden := .slechtHuurderschap { goedHuurder := false } :: o.gronden } : Woonopzegging).toewijsbaar v d = true := by
  simp [Woonopzegging.toewijsbaar, h, Huurgrond.toewijsbaar]

/-- Art. 7:277: de eerste dag waarop de verhuurder na een afwijzing opnieuw kan opzeggen. Bij verlenging voor onbepaalde tijd drie jaar nadat de beslissing onherroepelijk werd, bij verlenging voor bepaalde tijd drie maanden voor het einde (hier: als er vanaf die dag nog hoogstens drie maanden over zijn). -/
@[artikel "7:277" 1, artikel "7:277" 2]
def art7_277_magOpnieuw (onherroepelijk : Dag) (verlenging : Huurduur) (d : Dag) : Bool := match verlenging with
  | .onbepaald => decide (jarenLater onherroepelijk 3 ≤ d)
  | .bepaald einde => decide (einde ≤ maandenLater d 3)

/-- **Verliest de verhuurder, dan heeft de huurder drie jaar rust**, tenzij de rechter maar voor een bepaalde tijd verlengde. -/
theorem art7_277_rust : let u := Datum.nr ⟨2026, 3, 1⟩
    art7_277_magOpnieuw u .onbepaald (Datum.nr ⟨2029, 3, 1⟩) = true ∧ art7_277_magOpnieuw u .onbepaald (Datum.nr ⟨2029, 2, 28⟩) = false ∧ art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 3, 1⟩)) (Datum.nr ⟨2026, 12, 1⟩) = true ∧ art7_277_magOpnieuw u (.bepaald (Datum.nr ⟨2027, 3, 1⟩)) (Datum.nr ⟨2026, 11, 30⟩) = false := by decide +kernel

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

/-- Art. 7:275 lid 2 en 7:297 lid 2 en 3: de verhuurder schrikt van het voorgenomen bedrag en trekt binnen de gestelde termijn in. Dan beslist de rechter alleen nog over de proceskosten en loopt de huur door. -/
@[artikel "7:275" 2, artikel "7:297" 2, artikel "7:297" 3]
def alleenProceskosten (termijnTot : Dag) (ingetrokken : Option Dag) : Bool := ingetrokken.any (· ≤ termijnTot)

/-- **Wie voor sloop of renovatie eruit moet, krijgt een vast bedrag; wie voor de verhuurder zelf plaatsmaakt, alleen als de rechter het zegt.** Op een ligplaats krijgt de bewoner het minimum bij opzegging wel, maar bij een renovatie met behoud van de huur niet. -/
theorem art7_275_sloop (t m : Nat) : let r : Huurgrond := .eigenGebruik { gebruik := .renovatie false, dringendNodig := true, passendeWoonruimte := true }; let z : Huurgrond := .eigenGebruik { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true }
    r.minimumbijdrage voorbeeldHuis 750000 0 = 7500 ∧ r.minimumbijdrage voorbeeldHuis 750000 2000 = 5500 ∧ z.minimumbijdrage voorbeeldHuis m 0 = 0 ∧ z.tegemoetkomingMogelijk = true ∧ r.minimumbijdrage voorbeeldKamer m 0 = 0 ∧ (Huurgrond.omgevingsplan true true).minimumbijdrage .ligplaats 750000 0 = 7500 ∧
    art7_220_minimum .ligplaats true 750000 0 = 0 ∧ (Huurgrond.slechtHuurderschap {}).tegemoetkomingMogelijk = false ∧ (Huurgrond.slechtHuurderschap {}).minimumbijdrage voorbeeldHuis m 0 = 0 ∧ alleenProceskosten t (some t) = true ∧ alleenProceskosten t (some (t + 1)) = false ∧ alleenProceskosten t none = false := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, by decide, by decide, rfl, rfl, ?_, ?_, rfl⟩ <;> simp [alleenProceskosten, Nat.not_succ_le_self]

/-! ## Een smoes (art. 7:276 en 7:299) -/

/-- De verhuurder kreeg de huurder eruit om er zelf in te gaan of om te verkopen (art. 7:276 en 7:299). -/
@[artikel "7:276" 1, artikel "7:276" 2, artikel "7:299" 1, artikel "7:299" 2]
structure Voorgenomengebruik where
  /-- De opzegging steunde op eigen gebruik (of bij woonruimte op verkoop), en de vordering is toegewezen of de huurder stemde in. -/
  opDezeGrondGeeindigd : Bool := true
  einde : Dag
  /-- De dag waarop hij het verhuurde duurzaam in gebruik nam, of te koop zette. -/
  uitgevoerd : Option Dag := none
  /-- Hij bewijst dat hij het echt van plan was (`some true`), of de huurder bewijst van niet (`some false`). -/
  bewijs : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:276 lid 1 en 2 en 7:299 lid 1 en 2: moet de verhuurder schade vergoeden? Deed hij binnen een jaar niets, dan wordt aangenomen dat hij het niet van plan was. -/
@[artikel "7:276" 1, artikel "7:276" 2, artikel "7:299" 1, artikel "7:299" 2]
def Voorgenomengebruik.schadeplichtig (v : Voorgenomengebruik) : Bool := v.opDezeGrondGeeindigd && !v.bewijs.getD (v.uitgevoerd.any (· ≤ jarenLater v.einde 1))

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

/-- Art. 7:276 lid 1, 3 en 4 en 7:299 lid 1, 3 en 4: wat hij op dag `d` kan vorderen: de schade, en ten minste het bedrag dat de rechter bij de toewijzing al bepaalde. Na vijf jaar vervalt het. -/
@[artikel "7:276" 3, artikel "7:276" 4, artikel "7:299" 3, artikel "7:299" 4]
def Voorgenomengebruik.vergoeding (v : Voorgenomengebruik) (wie : Gedupeerde) (schade vooraf : Nat) (d : Dag) : Nat := if v.schadeplichtig && wie.gerechtigd && decide (d ≤ jarenLater v.einde 5) then max schade vooraf else 0

/-- **Staat het huis een jaar later nog leeg, dan moet de verhuurder uitleggen waarom.** Lukt dat niet, dan betaalt hij de schade van de huurder, tot vijf jaar na het einde. Trok hij er na elf maanden in, dan moet de huurder bewijzen dat het een smoes was. -/
theorem art7_276_leeg : let e := Datum.nr ⟨2026, 3, 1⟩; let v : Voorgenomengebruik := { einde := e }
    v.schadeplichtig = true ∧ Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some (Datum.nr ⟨2027, 3, 1⟩) } = false ∧ Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some (Datum.nr ⟨2027, 3, 2⟩) } = true ∧ Voorgenomengebruik.schadeplichtig { v with bewijs := some true } = false ∧
    Voorgenomengebruik.schadeplichtig { v with uitgevoerd := some e, bewijs := some false } = true ∧ Voorgenomengebruik.schadeplichtig { v with opDezeGrondGeeindigd := false } = false ∧ v.vergoeding .huurder 500000 200000 (Datum.nr ⟨2031, 3, 1⟩) = 500000 ∧ v.vergoeding .huurder 500000 200000 (Datum.nr ⟨2031, 3, 2⟩) = 0 ∧
    v.vergoeding .huurder 100000 200000 e = 200000 ∧ v.vergoeding (.onderhuurder false false) 500000 0 e = 0 ∧ v.vergoeding (.onderhuurder false true) 500000 0 e = 500000 ∧ v.vergoeding (.onderhuurder true false) 500000 0 e = 500000 := by decide +kernel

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

/-- Art. 7:281 lid 2: de schadeloosstelling van de huurder of onderhuurder: de schade, maar ten minste twee jaar huur als de huur nog een jaar of langer had geduurd, en anders een jaar huur. `zouEindigen`: de dag waarop de huur zonder ontbinding was geëindigd; `doorVerandering`: schade door veranderingen die kennelijk zijn gemaakt om meer te krijgen, telt niet. -/
@[artikel "7:281" 2]
def art7_281_schadeloos (jaarhuur : Nat) (ontbonden zouEindigen : Dag) (schade doorVerandering : Nat) : Nat := max (schade - doorVerandering) (if jarenLater ontbonden 1 ≤ zouEindigen then 2 * jaarhuur else jaarhuur)

/-- **Koopt de gemeente het huis voor een nieuwe weg, dan krijgt de huurder minstens een jaar huur, en meestal twee.** Een serre die hij er snel aan bouwde, telt niet mee. De verkoper zelf kan dit artikel niet gebruiken. -/
theorem art7_281_weg (j s : Nat) (o z : Dag) : let d := Datum.nr ⟨2026, 3, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩
    ({ overgang := .overdracht } : Functiewijziging).ontbinden = true ∧ ({ overgang := .overdracht, door := .ander } : Functiewijziging).ontbinden = false ∧ ({ overgang := .overdracht, functieToegedeeld := false } : Functiewijziging).ontbinden = false ∧
    ({ overgang := .overdracht, wilVerwezenlijken := false } : Functiewijziging).ontbinden = false ∧ art7_281_schadeloos 900000 d jaar 0 0 = 1800000 ∧ art7_281_schadeloos 900000 d (jaar - 1) 0 0 = 900000 ∧ art7_281_schadeloos 900000 d jaar 2500000 400000 = 2100000 ∧ j ≤ art7_281_schadeloos j o z s s := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [art7_281_schadeloos]; split <;> omega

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
    o.volgensRegels = true ∧ o.werktTegen = some (Datum.nr ⟨2026, 5, 1⟩) ∧ Woonopzegging.werktTegen { o with bepaaldeTijdTot := some (Datum.nr ⟨2026, 10, 1⟩) } = some (Datum.nr ⟨2026, 11, 1⟩) := by decide +kernel

/-- **De laatste dag telt nog mee.** Bij een einde in overleg loopt de huur tot en met die dag. Wordt de uitspraak op de ontruimingsdag onherroepelijk, dan is het die dag voorbij. Is er geen betaaldag waartegen de opzegging kan werken, dan loopt de huur door. -/
theorem art7_272_laatsteDag : let h : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let o : Woonopzegging := { door := .verhuurder, op := Datum.nr ⟨2026, 3, 10⟩, tegen := Datum.nr ⟨2026, 10, 1⟩, betaaldagen := betaaldagen2026, gronden := [.omgevingsplan true true] }
    let mei := Datum.nr ⟨2026, 5, 31⟩; let u := Datum.nr ⟨2027, 5, 1⟩
    ({ huur := h, samenBeeindigd := some mei } : Woonverloop).loopt mei = true ∧ ({ huur := h, samenBeeindigd := some mei } : Woonverloop).loopt (mei + 1) = false ∧ ({ huur := h, opzegging := some o, beslissing := some (u, .toegewezen u) } : Woonverloop).loopt u = false ∧
    ({ huur := h, opzegging := some { o with door := .huurder, betaaldagen := [] } } : Woonverloop).loopt u = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
