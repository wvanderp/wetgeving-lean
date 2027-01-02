import Basis.Kalender
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.Toepassingsbereik

/-!
# Wet Nationale ombudsman, art. 1b–1d, 18, 19 en 19a: een eigen ombudsman, de kosten en het overgangsrecht

Bron: BWBR0003372, toestand 2022-07-01.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Register en vergoeding (art. 1b–1d) -/

/-- Een besluit dat de Nationale ombudsman ontving om een eigen voorziening in te stellen of te beëindigen (art. 1b). -/
@[artikel "1b" 1, artikel "1b" 2]
structure Melding where
  overheid : Decentraal
  /-- `true`: ingesteld; `false`: beëindigd. -/
  ingesteld : Bool
  /-- Lid 1: de ontvangst is "onverwijld" bevestigd (oordeel). -/
  onverwijldBevestigd : Bool
  deriving DecidableEq, Repr

/-- Art. 1b lid 2: de openbare registratie: alle overheden met een eigen voorziening. Een beëindiging haalt de overheid eruit. De nieuwste melding staat achteraan. -/
@[artikel "1b" 2]
def register (l : List Melding) : List Decentraal :=
  l.foldl (fun r m => if m.ingesteld then (if r.contains m.overheid then r else r ++ [m.overheid]) else r.filter (· != m.overheid)) []

/-- Art. 1b lid 1 en 2 en art. 1d: de Nationale ombudsman bevestigt elke melding
onverwijld en maakt de actuele registratie openbaar. De volgorde in het openbare register is vrij. -/
@[artikel "1b" 1, artikel "1b" 2, artikel "1d"]
def art1b_voldaan (l : List Melding) (openbaar : List Decentraal) (alsBijzondere : Option Functie := none) : Bool :=
  let verwacht := register l
  alsBijzondere.isSome ||
    (l.all (·.onverwijldBevestigd) && openbaar.all verwacht.contains && verwacht.all openbaar.contains)

/-- De overheid die het laatst een eigen voorziening instelde, mag vooraan staan.
Een ontbrekende of onterecht opgenomen overheid maakt de registratie onvolledig of onjuist. -/
theorem art1b_registerVolledig :
    let l : List Melding := [⟨.provincie, true, true⟩, ⟨.gemeente, true, true⟩]
    art1b_voldaan l [.gemeente, .provincie] = true ∧
    art1b_voldaan l [.gemeente] = false ∧
    art1b_voldaan l [.provincie, .gemeente, .waterschap] = false := by decide

/-- De bijzondere ombudsmannen hebben geen plichten om meldingen te bevestigen of openbaar te registreren. -/
theorem art1d_geenRegisterplicht (l : List Melding) (openbaar : List Decentraal) (f : Functie) :
    art1b_voldaan l openbaar (some f) = true := by simp [art1b_voldaan]

/-- Wie zijn eigen ombudsman afschaft, verdwijnt uit het register, en wie er opnieuw een instelt, komt terug. -/
theorem register_beeindigd (l : List Melding) (d : Decentraal) (b : Bool) :
    d ∉ register (l ++ [⟨d, false, b⟩]) ∧ d ∈ register (l ++ [⟨d, true, b⟩]) := by
  constructor
  · simp [register]
  · simp only [register, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_true]
    split
    · next h => simpa using h
    · simp

/-- Eén melding zonder snelle bevestiging is al te veel. -/
theorem art1b_elkeMelding (l : List Melding) (m : Melding) (h : m ∈ l) (hb : m.onverwijldBevestigd = false) (r : List Decentraal) : art1b_voldaan l r = false := by
  have hf : l.all (·.onverwijldBevestigd) = false := List.all_eq_false.mpr ⟨m, h, by simp [hb]⟩
  simp [art1b_voldaan, hf]

/-- Art. 1c lid 1 en 1d: is de overheid de vergoeding verschuldigd? `alsBijzondere`: het verzoek werd behandeld door de Kinder- of Veteranenombudsman in die functie; dan gelden art. 1b en
1c niet. Interpretatiekeuze: wie een eigen voorziening heeft, betaalt niet, ook niet voor de verzoeken over boa's die toch bij de Nationale ombudsman komen. -/
@[artikel "1c" 1, artikel "1d"]
def vergoedingVerschuldigd (l : List Melding) (d : Decentraal) (alsBijzondere : Option Functie) : Bool := !(register l).contains d && alsBijzondere.isNone

/-- **Betalen of zelf regelen.** Een gemeente betaalt aan het Rijk precies zolang zij niet in het register van eigen voorzieningen staat. -/
theorem vergoeding_iff_nietInRegister (l : List Melding) (d : Decentraal) : vergoedingVerschuldigd l d none = true ↔ d ∉ register l := by
  simp [vergoedingVerschuldigd]

/-- **De Kinderombudsman en de Veteranenombudsman kosten een gemeente niets.** -/
theorem vergoeding_nietVoorKinderen (l : List Melding) (d : Decentraal) (f : Functie) : vergoedingVerschuldigd l d (some f) = false := by
  simp [vergoedingVerschuldigd]

/-- Wat bij of krachtens algemene maatregel van bestuur moet zijn geregeld (art. 1c lid 2). -/
@[artikel "1c" 2]
structure Vergoedingsregels where
  /-- a -/
  berekening : Bool
  /-- b -/
  wijzeVanBetaling : Bool
  /-- c -/
  tijdstip : Bool
  deriving DecidableEq, Repr

@[artikel "1c" 2]
def Vergoedingsregels.volledig (r : Vergoedingsregels) : Bool := r.berekening && r.wijzeVanBetaling && r.tijdstip

/-! ## Een wisseling van ombudsman (art. 18) -/

/-- De periode waarin een overheid een eigen voorziening heeft. -/
@[artikel "18"]
structure Voorziening where
  ingang : Dag
  /-- De eerste dag zonder eigen voorziening. -/
  einde : Option Dag := none
  deriving DecidableEq, Repr

@[artikel "18"]
def Voorziening.geldtOp (v : Voorziening) (d : Dag) : Bool := decide (v.ingang ≤ d) && v.einde.all fun e => decide (d < e)

/-- Bij wie een verzoek binnenkwam en wie het op dag `nu` behandelt. Art. 1a lid 1 onder b: zonder eigen voorziening de Nationale ombudsman. Art. 18: wat hij vóór de ingangsdatum ontving,
houdt hij. -/
@[artikel "1a" 1, artikel "18"]
def behandelaar (v : Voorziening) (doorNationaleOntvangen : Option Dag) (nu : Dag) : Awb.Ombudsman :=
  if !v.geldtOp nu || doorNationaleOntvangen.any (· < v.ingang) then .nationaal else .decentraal

/-- **Een klacht die al bij de Nationale ombudsman ligt, verhuist niet mee naar de nieuwe gemeentelijke ombudsman**: wat op de dag vóór de ingang binnen was, blijft daar. Wat op de dag zelf
binnenkomt, is voor de nieuwe. -/
theorem wisseling_lopendeKlacht (v : Voorziening) (nu : Dag) (h : v.geldtOp nu = true) :
    (∀ d, d < v.ingang → behandelaar v (some d) nu = .nationaal) ∧ behandelaar v (some v.ingang) nu = .decentraal ∧ behandelaar v none nu = .decentraal := by
  refine ⟨fun d hd => by simp [behandelaar, hd], by simp [behandelaar, h], by simp [behandelaar, h]⟩

/-- **Omgekeerd is er niets geregeld.** Houdt de eigen ombudsman op, dan is vanaf die dag de Nationale ombudsman bevoegd, ook voor een klacht die de oude nog niet had afgedaan. Art. 18 gaat
alleen over instellen. -/
theorem beeindiging_zonderOvergang (v : Voorziening) (e nu : Dag) (h : v.einde = some e) (hn : e ≤ nu) (o : Option Dag) : behandelaar v o nu = .nationaal := by
  have : ¬ nu < e := Nat.not_lt.mpr hn
  simp [behandelaar, Voorziening.geldtOp, h, this]

/-! ## Een nieuw uitgezonderd bestuursorgaan (art. 19) -/

/-- Art. 19: kan men na de uitzondering bij amvb nog klagen over iets van daarvóór? "Tot een jaar na inwerkingtreding": op de dag precies een jaar later niet meer. -/
@[artikel "19"]
def art19_nogMogelijk (inwerkingtreding gedraging ingediend : Dag) : Bool :=
  decide (gedraging < inwerkingtreding) && decide (ingediend < Kalender.jarenLater inwerkingtreding 1)

/-- Art. 1a lid 1 onder e met art. 19: kan over dit andere bestuursorgaan worden geklaagd? -/
@[artikel "1a" 1, artikel "19"]
def verzoekMogelijk (uitgezonderdSinds : Option Dag) (gedraging ingediend : Dag) : Bool :=
  ({ orgaan := .ander, uitgezonderd := uitgezonderdSinds.any (· ≤ ingediend) } : Gedraging).onderDeWet ||
    uitgezonderdSinds.any fun s => art19_nogMogelijk s gedraging ingediend

/-- **Wie door de uitzondering wordt verrast, heeft nog een jaar.** Een uitzondering die op 1 juli 2026 ingaat, laat klachten over juni 2026 toe tot en met 30 juni 2027, en over juli 2026 niet. -/
theorem art19_eenJaar : let s := Datum.nr ⟨2026, 7, 1⟩
    verzoekMogelijk (some s) (Datum.nr ⟨2026, 6, 30⟩) (Datum.nr ⟨2027, 6, 30⟩) = true ∧ verzoekMogelijk (some s) (Datum.nr ⟨2026, 6, 30⟩) (Datum.nr ⟨2027, 7, 1⟩) = false ∧
      verzoekMogelijk (some s) s s = false ∧ verzoekMogelijk (some s) (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 6, 30⟩) = true := by decide +kernel

/-- Zonder uitzondering kan het altijd. -/
theorem verzoekMogelijk_zonderUitzondering (g i : Dag) : verzoekMogelijk none g i = true := by
  simp only [verzoekMogelijk, Option.any_none, Bool.or_false]; decide

/-! ## Caribisch Nederland (art. 19a) -/

/-- De Wet openbare lichamen Bonaire, Sint Eustatius en Saba trad op 10 oktober 2010 in werking (BWBR0028142). -/
@[artikel "19a" 1]
def wolbesInwerking : Datum := ⟨2010, 10, 10⟩

/-- Art. 19a lid 1: is de wet op dag `op` van toepassing op de besturen van de eilanden? De eerste twee jaar alleen als de ombudsman daartoe besloot, op gezamenlijk verzoek van de eilandsraden,
en vanaf de dag die hij bepaalde. -/
@[artikel "19a" 1]
def art19a_onderDeWet (gezamenlijkVerzoek : Bool) (besluitVanaf : Option Dag) (op : Dag) : Bool :=
  decide (Kalender.jarenLater wolbesInwerking.nr 2 ≤ op) || (gezamenlijkVerzoek && besluitVanaf.any fun d => decide (d ≤ op))

/-- Art. 19a lid 2: het besluit staat in de Staatscourant en in de afkondigingsbladen van de openbare lichamen. -/
@[artikel "19a" 2]
def art19a_bekendgemaakt (staatscourant afkondigingsbladen : Bool) : Bool := staatscourant && afkondigingsbladen

/-- **Art. 19a is uitgewerkt.** Sinds 10 oktober 2012 geldt de wet op de eilanden zonder verzoek en zonder besluit; daarvoor hield één eilandsraad die niet meedeed het voor alle drie tegen. -/
theorem art19a_uitgewerkt : (∀ v b (op : Dag), Datum.nr ⟨2012, 10, 10⟩ ≤ op → art19a_onderDeWet v b op = true) ∧
    (∀ b, art19a_onderDeWet false b (Datum.nr ⟨2012, 10, 9⟩) = false) ∧ (∀ a b, art19a_bekendgemaakt a b = true ↔ a = true ∧ b = true) ∧
      art19a_onderDeWet true (some (Datum.nr ⟨2011, 1, 1⟩)) (Datum.nr ⟨2011, 1, 1⟩) = true := by
  have h : Kalender.jarenLater wolbesInwerking.nr 2 = Datum.nr ⟨2012, 10, 10⟩ := by decide +kernel
  refine ⟨fun v b op ho => ?_, fun b => ?_, by decide, by decide +kernel⟩
  · simp [art19a_onderDeWet, h, ho]
  · rw [art19a_onderDeWet, h]
    have : ¬ Datum.nr ⟨2012, 10, 10⟩ ≤ Datum.nr ⟨2012, 10, 9⟩ := by decide +kernel
    simp [this]

end Wetgeving.WetNationaleOmbudsman
