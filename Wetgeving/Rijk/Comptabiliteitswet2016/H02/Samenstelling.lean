import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Begrotingsfonds
import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen

/-!
# Comptabiliteitswet 2016: welke begrotingen er zijn en wat erin staat (art. 2.1–2.10, 2.12, 4.3 en 4.4)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## De begrotingen (art. 2.1) -/

/-- De begrotingen die samen de rijksbegroting vormen (art. 2.1 lid 1, 3, 4 en 5). -/
@[artikel "2.1" 1, artikel "2.1" 3, artikel "2.1" 4, artikel "2.1" 5]
inductive Begroting where
  /-- Lid 3: van een ministerie. -/
  | departementaal
  /-- Lid 4. -/
  | college (c : College)
  /-- Lid 5 onder a. -/
  | koning | nationaleSchuld
  /-- Lid 5 onder b: alleen als de bedragen niet in een departementale begroting staan. -/
  | koninkrijksrelaties
  /-- Lid 5 onder c, beheerd door de minister die de instellingswet noemt (art. 2.11 lid 3). -/
  | fonds (beheerder : Minister)
  /-- Lid 5 onder d, beheerd door de minister die de instellingswet noemt (art. 2.12 lid 3). -/
  | programma (beheerder : Minister)
  deriving DecidableEq, Repr

/-- Art. 2.1 lid 6–8: staat de bedrijfsvoering in deze begroting? `none`: de wet zegt het niet. -/
@[artikel "2.1" 6, artikel "2.1" 7, artikel "2.1" 8]
def Begroting.bedrijfsvoering : Begroting → Option Bool
  | .departementaal | .college _ => some true
  | .fonds _ | .programma _ => some false
  | .koning | .nationaleSchuld | .koninkrijksrelaties => none

/-- Een onderdeel van het Rijk dat geld nodig heeft. -/
@[artikel "2.1" 2, artikel "2.1" 4, artikel "2.1" 6]
inductive Rijksonderdeel where
  | ministerie
  | college (c : College)
  /-- De Raad voor de rechtspraak en de gerechten staan niet in de lijst van colleges van art. 1.1. -/
  | rechtspraak
  deriving DecidableEq, Repr

/-- Art. 2.1 lid 4 en 6: in welke begroting het onderdeel staat. Wat geen college is, valt onder het beleid van een ministerie. -/
@[artikel "2.1" 4, artikel "2.1" 6]
def Rijksonderdeel.begroting : Rijksonderdeel → Begroting
  | .college c => .college c
  | .ministerie | .rechtspraak => .departementaal

/-! ## Wie de begroting beheert (art. 4.3 en 4.4) -/

/-- Art. 4.3 en 4.4 lid 1 en 2: de minister die verantwoordelijk is voor het beheer. Bij een departementale begroting is dat de minister van dat ministerie (`eigen`). -/
@[artikel "4.3" 1, artikel "4.3" 2, artikel "4.3" 3, artikel "4.4" 1, artikel "4.4" 2]
def Begroting.beheerder (eigen : Minister) : Begroting → Minister
  | .departementaal => eigen
  | .college .kabinetVanDeKoning | .college .commissieVanToezicht | .koning => .algemeneZaken
  | .college _ | .koninkrijksrelaties => .binnenlandseZaken
  | .nationaleSchuld => .financien
  | .fonds m | .programma m => m

/-- Art. 4.4 lid 3: het dagelijkse beheer ligt bij het college zelf: begrotingsbeheer, financieel beheer, materiële bedrijfsvoering en administratie. -/
@[artikel "4.4" 3]
def Begroting.collegeBeheert : Begroting → Bool
  | .college _ => true
  | _ => false

/-- Art. 4.4 lid 4: de afspraken over dat beheer laten de staatsrechtelijke positie van het college heel (oordeel). -/
@[artikel "4.4" 4]
def afsprakenInOrde (gemaakt recht_aanPositie : Bool) : Bool := gemaakt && recht_aanPositie

/-- **Alleen het Kabinet van de Koning en de CTIVD vallen onder Algemene Zaken; de andere negen colleges onder Binnenlandse Zaken.** Zo beheert de minister van BZK de begroting van de Tweede Kamer die hem controleert. Het college voert zijn beheer wel zelf. -/
theorem colleges_beheerder (c : College) (e : Minister) (g r : Bool) : ((Begroting.college c).beheerder e = .algemeneZaken ↔ c = .kabinetVanDeKoning ∨ c = .commissieVanToezicht) ∧ ((Begroting.college c).beheerder e = .algemeneZaken ∨ (Begroting.college c).beheerder e = .binnenlandseZaken) ∧
    (Begroting.college c).collegeBeheert = true ∧ (afsprakenInOrde g r = true ↔ g = true ∧ r = true) := by
  cases c <;> cases g <;> cases r <;> simp [Begroting.beheerder, Begroting.collegeBeheert, afsprakenInOrde]

/-- **Een college heeft een eigen begroting, de rechter niet.** Het geld van de rechtspraak staat in de begroting van een ministerie, en wordt dus door de minister beheerd. -/
theorem rechtspraak_geenEigenBegroting (o : Rijksonderdeel) (e : Minister) : (o.begroting = .departementaal ↔ ∀ c, o ≠ .college c) ∧ Rijksonderdeel.rechtspraak.begroting.beheerder e = e ∧ Rijksonderdeel.rechtspraak.begroting.collegeBeheert = false ∧ o.begroting.bedrijfsvoering = some true := by
  cases o <;> simp [Rijksonderdeel.begroting, Begroting.beheerder, Begroting.collegeBeheert, Begroting.bedrijfsvoering]

/-! ## Programmabegroting (art. 2.12) -/

/-- Een programmabegroting: het geld van een minister zonder eigen ministerie. -/
@[artikel "2.12" 1, artikel "2.12" 2, artikel "2.12" 3]
structure Programmabegroting where
  /-- Lid 1: de minister voor wie zij is. -/
  voor : Minister
  /-- Lid 1: afgezonderd beheer is wenselijk (oordeel). -/
  wenselijk : Bool
  /-- Lid 2: ingesteld bij een wet tot vaststelling van de begrotingsstaten. -/
  bijBegrotingswet : Bool
  /-- Lid 3: de wet zegt wie haar beheert. -/
  beheerderBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 2.12: is zij goed ingesteld? -/
@[artikel "2.12" 1, artikel "2.12" 2, artikel "2.12" 3]
def Programmabegroting.voldoet (p : Programmabegroting) : Bool := p.voor == .zonderPortefeuille && p.wenselijk && p.bijBegrotingswet && p.beheerderBepaald

/-- **Een fonds vraagt een eigen wet met de handtekening van Financiën, een programmabegroting niet**: die komt mee met de jaarlijkse begrotingswet. Geen van beide toont wat het beheer zelf kost. -/
theorem fonds_naastProgramma (m : Minister) (w b c : Bool) : (Begrotingsfonds.mk true true false true true true).voldoet = false ∧ ((Programmabegroting.mk m w b c).voldoet = true ↔ m = .zonderPortefeuille ∧ w = true ∧ b = true ∧ c = true) ∧ (Begroting.fonds m).bedrijfsvoering = some false ∧ (Begroting.programma m).bedrijfsvoering = some false ∧
    (Begroting.fonds m).beheerder .vakminister = m := by
  cases m <;> cases w <;> cases b <;> cases c <;> decide

/-! ## Begrotingsstaat en begrotingsartikel (art. 2.2, 2.3, 2.5, 2.7 en 2.8) -/

/-- Soorten begrotingsartikelen. -/
@[artikel "2.7" 1, artikel "2.8"]
inductive Artikelsoort where
  | gewoon
  /-- Art. 2.7: geld dat nog over andere artikelen wordt verdeeld. -/
  | nogOnverdeeld
  /-- Art. 2.8: openbaarmaking is niet in het belang van de Staat. -/
  | geheim
  deriving DecidableEq, Repr

/-- Een begrotingsartikel met zijn ramingen, in euro (art. 2.5). -/
@[artikel "2.5"]
structure Begrotingsartikel where
  nummer : Nat
  omschrijving : String
  verplichtingen : Int
  uitgaven : Int
  ontvangsten : Int
  soort : Artikelsoort := .gewoon
  deriving DecidableEq, Repr

/-- Art. 2.2: een begroting is de begrotingsstaat met een toelichting per artikel. -/
@[artikel "2.2"]
structure Begrotingsstuk where
  staat : List Begrotingsartikel
  /-- De nummers van de toegelichte artikelen. -/
  toegelicht : List Nat
  deriving DecidableEq, Repr

/-- Art. 2.7 lid 3: alleen bij "Nog onverdeeld" kan de raming van de uitgaven negatief zijn, bijvoorbeeld bij een bezuiniging die nog moet worden ingevuld. Interpretatiekeuze: dat de wet dit hier apart toestaat, betekent dat het elders niet kan. -/
@[artikel "2.7" 1, artikel "2.7" 3]
def Begrotingsartikel.ramingMogelijk (a : Begrotingsartikel) : Bool := a.soort == .nogOnverdeeld || decide (0 ≤ a.uitgaven)

/-- Art. 2.2, 2.5 en 2.7: is de begroting compleet? -/
@[artikel "2.2", artikel "2.5"]
def Begrotingsstuk.inOrde (b : Begrotingsstuk) : Bool := !b.staat.isEmpty && b.staat.all fun a => b.toegelicht.contains a.nummer && a.ramingMogelijk

/-- Art. 2.3 lid 3 en 4 en 2.7 lid 2: mag er in totaal zoveel ten laste van dit artikel komen? Het geautoriseerde bedrag is een maximum, en van "Nog onverdeeld" wordt niets uitgegeven. -/
@[artikel "2.3" 3, artikel "2.3" 4, artikel "2.7" 2]
def Begrotingsartikel.magUitgeven (a : Begrotingsartikel) (totaal : Nat) : Bool := if a.soort = .nogOnverdeeld then totaal == 0 else decide ((totaal : Int) ≤ a.uitgaven)

/-- **Een meevaller op het ene artikel dekt een tegenvaller op het andere niet.** Samen blijft de minister binnen 300 miljoen, maar het tweede artikel gaat over zijn maximum; daarvoor is een wijzigingswet nodig. -/
theorem autorisatie_perArtikel : let wegen : Begrotingsartikel := ⟨1, "Wegen", 200, 200, 0, .gewoon⟩
    let spoor : Begrotingsartikel := ⟨2, "Spoor", 100, 100, 0, .gewoon⟩
    150 + 110 ≤ wegen.uitgaven + spoor.uitgaven ∧ wegen.magUitgeven 150 = true ∧ spoor.magUitgeven 110 = false ∧ spoor.magUitgeven 100 = true := by decide

/-- **"Nog onverdeeld" is een potje waar niemand uit mag betalen**, hoeveel er ook in zit. Een geheim artikel is gewoon uit te geven tot het maximum: geheim is waarvoor, niet hoeveel. -/
theorem bijzondereArtikelen (n t : Nat) (o : String) (v u i : Int) : ((Begrotingsartikel.mk n o v u i .nogOnverdeeld).magUitgeven t = true ↔ t = 0) ∧ (Begrotingsartikel.mk n o v u i .nogOnverdeeld).ramingMogelijk = true ∧ ((Begrotingsartikel.mk n o v u i .gewoon).ramingMogelijk = true ↔ 0 ≤ u) ∧
    (Begrotingsartikel.mk n o v u i .geheim).magUitgeven t = (Begrotingsartikel.mk n o v u i .gewoon).magUitgeven t := by simp [Begrotingsartikel.magUitgeven, Begrotingsartikel.ramingMogelijk]

/-- Zonder toelichting is er geen begroting, hoe goed de tabel ook klopt. -/
theorem begrotingsstuk_toelichting (a : Begrotingsartikel) : (Begrotingsstuk.mk [a] []).inOrde = false ∧ (Begrotingsstuk.mk [a] [a.nummer]).inOrde = a.ramingMogelijk ∧ (Begrotingsstuk.mk [] []).inOrde = false := by simp [Begrotingsstuk.inOrde]

/-- Art. 2.3 lid 1 en 2: kunnen deze begrotingsstaten in één wet? De lijst geeft per staat de verantwoordelijke minister. -/
@[artikel "2.3" 1, artikel "2.3" 2]
def inEenWet (verantwoordelijken : List Minister) : Bool :=
  match verantwoordelijken with
  | [] => false
  | m :: rest => rest.all (· == m)

/-- Art. 2.3 lid 5: moet een wijziging uit de Tweede Kamer ook in de begroting van latere jaren staan? -/
@[artikel "2.3" 5]
def amendementWerktDoor (structureel kamerBeoogdeDat zwaarwegendeReden : Bool) : Bool := structureel && kamerBeoogdeDat && !zwaarwegendeReden

/-- Art. 2.3 lid 5, tweede zin: neemt de minister haar niet over, dan hoort de Kamer dat. -/
@[artikel "2.3" 5]
def moetNietOvernemenMelden (structureel kamerBeoogdeDat zwaarwegendeReden : Bool) : Bool := structureel && kamerBeoogdeDat && zwaarwegendeReden

/-- **Een structureel amendement verdwijnt niet stil.** Het staat ook in de volgende begrotingen, of de Kamer krijgt bericht waarom niet; nooit allebei. De begrotingen van de Kamer en de Raad van State kunnen in één wet, die van de Koning kan daar niet bij. -/
theorem amendement_doorwerking (z : Bool) (e : Minister) : (amendementWerktDoor true true z = !moetNietOvernemenMelden true true z) ∧ amendementWerktDoor false true z = false ∧ amendementWerktDoor true false z = false ∧
    inEenWet ([.college .statenGeneraal, .college .raadVanState].map (Begroting.beheerder e)) = true ∧ inEenWet ([.college .statenGeneraal, .koning].map (Begroting.beheerder e)) = false ∧ inEenWet [] = false := by cases z <;> cases e <;> decide

/-! ## De Koning en de staatsschuld (art. 2.9 en 2.10) -/

/-- Een uitgave rond het koningschap. -/
@[artikel "2.9"]
inductive Koningsuitgave where
  /-- a: een uitkering aan een lid van het koninklijk huis. -/
  | uitkering
  /-- b: zij hangt functioneel met het koningschap samen. -/
  | functioneel
  | ander
  deriving DecidableEq, Repr

/-- Art. 2.9: hoort de uitgave in de begroting van de Koning? -/
@[artikel "2.9"]
def Koningsuitgave.inBegrotingKoning (u : Koningsuitgave) : Bool := u != .ander

vereist Grondwet art "40" lid 1 voor Koningsuitgave.inBegrotingKoning omdat "uitkeringen aan leden van het koninklijk huis"
vereist WetFinancieelStatuutKoninklijkHuis voor Koningsuitgave.inBegrotingKoning omdat "de hoogte van de uitkeringen"

/-- Een transactie op de financiële markten of een andere stroom in de begroting van Nationale Schuld (art. 2.10 lid 1). -/
@[artikel "2.10" 1]
inductive Schuldstroom where
  /-- a en b: hoofdsom van een transactie, met de oorspronkelijke looptijd in dagen; `jaar` is het aantal dagen van een jaar. -/
  | marktHoofdsom (looptijd jaar : Nat)
  /-- c: leningen aan derden en agentschappen die schatkistbankieren. -/
  | lening
  /-- d: het saldo van de rekeningen-courant bij de schatkist. -/
  | rekeningCourant
  /-- e: rente, boete, kosten en provisie. -/
  | rente
  /-- f: betalingsverkeer met een centrale kas. -/
  | betalingsverkeer
  /-- g: door de minister van Financiën aangewezen. -/
  | aangewezen
  deriving DecidableEq, Repr

/-- Hoe de stroom in de begroting staat. -/
@[artikel "2.10" 1]
inductive Weergave where
  /-- Uitgaven en ontvangsten apart. -/
  | bruto
  /-- Alleen de verandering tussen 31 december en 31 december. -/
  | mutatie
  deriving DecidableEq, Repr

/-- Art. 2.10 lid 1: precies één jaar telt als kort ("maximaal één jaar"). -/
@[artikel "2.10" 1]
def Schuldstroom.weergave : Schuldstroom → Weergave
  | .marktHoofdsom looptijd jaar => if jaar < looptijd then .bruto else .mutatie
  | .rekeningCourant => .mutatie
  | _ => .bruto

/-- Art. 2.10 lid 2: wat uit de begroting mag blijven en dan pas als slotverschil verschijnt. -/
@[artikel "2.10" 2]
def Schuldstroom.magPasAchteraf (s : Schuldstroom) : Bool := s.weergave == .mutatie

/-- **Een lening van precies een jaar is kort.** Van korte leningen ziet het parlement alleen de verandering over het jaar, en soms pas achteraf; van een lening van een dag langer elke euro vooraf. Rente staat er altijd in. -/
theorem schuld_kortOfLang : (Schuldstroom.marktHoofdsom 365 365).magPasAchteraf = true ∧ (Schuldstroom.marktHoofdsom 366 365).magPasAchteraf = false ∧ Schuldstroom.rekeningCourant.magPasAchteraf = true ∧ [Schuldstroom.lening, .rente, .betalingsverkeer, .aangewezen].any (·.magPasAchteraf) = false ∧
    (Begroting.nationaleSchuld).beheerder .vakminister = .financien ∧ Begroting.koning.beheerder .vakminister = .algemeneZaken ∧ Begroting.koninkrijksrelaties.beheerder .vakminister = .binnenlandseZaken ∧ [Koningsuitgave.uitkering, .functioneel, .ander].map (·.inBegrotingKoning) = [true, true, false] := by decide

end Wetgeving.Comptabiliteitswet2016
