import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Ombudsman
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Wet gemeenschappelijke regelingen: een regeling treffen, wijzigen en verlaten (art. 1 lid 2–5, 10 lid 2 en 4–8, 10a en 11)

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Art. 1 komt terug in art. 40, 50, 51, 61, 73, 83 en 124. Wat een regeling verplicht bevat, staat in `H01/Inhoud.lean`.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Wanneer telt iets als treffen? (lid 5) -/

/-- Wat deelnemers met een regeling doen. -/
@[artikel "1" 5, artikel "9" 1, artikel "26" 4]
inductive Handeling where
  | treffen | wijzigen | toetreden | uittreden | opheffen | verlengen
  deriving DecidableEq, Repr

/-- Lid 5: "Onder het treffen van een regeling wordt in dit artikel mede verstaan het wijzigen van, het toetreden tot en het uittreden uit een regeling." Opheffen en verlengen staan er niet bij. -/
@[artikel "1" 5, artikel "40" 5, artikel "50" 5, artikel "51" 5, artikel "61" 5, artikel "73" 5, artikel "83" 5, artikel "124" 5]
def Handeling.alsTreffen : Handeling → Bool
  | .treffen | .wijzigen | .toetreden | .uittreden => true
  | .opheffen | .verlengen => false

/-! ## Het ontwerp naar de raad (lid 2 en 3) -/

/-- Wie een regeling treft: per soort overheid de organen. -/
@[artikel "1" 2, artikel "51" 2, artikel "61" 2, artikel "73" 2, artikel "83" 2]
abbrev Partijen := Overheid → Organen

/-- Lid 2, slot: is de regeling "getroffen of mede getroffen" door de vertegenwoordigende organen, zodat het ontwerp niet naar hen hoeft? In hoofdstuk IV gaat het om de organen "van de
deelnemende gemeenten en provincies", in de andere mengvormen staat "of". Letterlijk zijn in hoofdstuk IV dus beide nodig. -/
@[artikel "1" 2, artikel "40" 2, artikel "50" 2, artikel "51" 2, artikel "61" 2, artikel "73" 2, artikel "83" 2, artikel "124" 2]
def raadTreftMee (h : Hoofdstuk) (p : Partijen) : Bool :=
  if h == .gemeentenProvincies then h.overheden.all (p · |>.raad) else h.overheden.any (p · |>.raad)

/-- Lid 2: moet het ontwerp naar de vertegenwoordigende organen van de deelnemers? -/
@[artikel "1" 2, artikel "40" 2, artikel "50" 2, artikel "51" 2, artikel "61" 2, artikel "73" 2, artikel "83" 2, artikel "124" 2]
def ontwerpToezenden (h : Hoofdstuk) (p : Partijen) (wat : Handeling) : Bool := wat.alsTreffen && !raadTreftMee h p

/-- **Doet een gemeenteraad mee en van de andere overheid alleen het dagelijks bestuur, dan maakt "en" of "of" het verschil.** Provinciale staten krijgen het ontwerp, het algemeen bestuur van
een waterschap niet, hoewel ook dat zijn toestemming moet geven (lid 4). -/
theorem ontwerp_enOfOf : let p : Partijen := fun o => if o == .gemeente then ⟨true, true, false⟩ else ⟨false, true, false⟩
    ontwerpToezenden .gemeentenProvincies p .treffen = true ∧ ontwerpToezenden .gemeentenWaterschappen p .treffen = false ∧ ontwerpToezenden .alleDrie p .treffen = false := by decide

/-- Alleen als geen raad meedoet, gaat het ontwerp rond; bij elke handeling van lid 5, niet bij opheffing. -/
theorem ontwerp_wanneer (h : Hoofdstuk) (r c v : Bool) (w : Handeling) : ontwerpToezenden h (fun _ => ⟨r, c, v⟩) w = (w.alsTreffen && !r) := by
  cases h <;> cases r <;> simp [ontwerpToezenden, raadTreftMee, Hoofdstuk.overheden]

/-- Lid 3: de laatste dag voor een zienswijze over het ontwerp: acht weken. Alleen art. 1 zegt dat zij lopen "na ontvangst van het ontwerp"; hier geldt dat ook voor de andere hoofdstukken. -/
@[artikel "1" 3, artikel "40" 3, artikel "50" 3, artikel "51" 3, artikel "61" 3, artikel "73" 3, artikel "83" 3, artikel "124" 3]
def zienswijzeOntwerpUiterlijk (ontvangst : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ontvangst (.weken 8)

/-- Wat een raad met het ontwerp doet (lid 3). -/
@[artikel "1" 3, artikel "40" 3, artikel "50" 3, artikel "51" 3, artikel "61" 3, artikel "73" 3, artikel "83" 3, artikel "124" 3]
inductive Raadsreactie where
  | zienswijze (op : Dag)
  /-- Hij laat weten geen zienswijze te hebben. -/
  | afgezien (op : Dag)
  | stil
  deriving DecidableEq, Repr

/-- Lid 3: kan het college op dag `d` verder? Als de raad heeft gereageerd of de acht weken voorbij zijn. -/
@[artikel "1" 3, artikel "40" 3, artikel "50" 3, artikel "51" 3, artikel "61" 3, artikel "73" 3, artikel "83" 3, artikel "124" 3]
def Raadsreactie.afgerond (r : Raadsreactie) (ontvangst d : Dag) : Bool :=
  match r with
  | .zienswijze op | .afgezien op => decide (op ≤ d)
  | .stil => (zienswijzeOntwerpUiterlijk ontvangst).any (decide <| · < d)

/-- **Een ontwerp van 1 juli 2026 ligt een stille raad tot en met 26 augustus**: het zomerreces schort de acht weken niet op. Een dag later kan het college verder. -/
theorem zienswijze_zomer : let o := Datum.nr ⟨2026, 7, 1⟩
    zienswijzeOntwerpUiterlijk o = some (Datum.nr ⟨2026, 8, 26⟩) ∧ Raadsreactie.stil.afgerond o (Datum.nr ⟨2026, 8, 26⟩) = false ∧
    Raadsreactie.stil.afgerond o (Datum.nr ⟨2026, 8, 27⟩) = true := by decide +kernel

/-- Een reactie maakt de weg vrij vanaf haar eigen dag, niet eerder. -/
theorem reactie_vanaf (op : Nat) (o : Dag) : (Raadsreactie.zienswijze (op + 1)).afgerond o op = false ∧ (Raadsreactie.zienswijze op).afgerond o op = true ∧
    (Raadsreactie.afgezien (op + 1)).afgerond o op = false ∧ (Raadsreactie.afgezien op).afgerond o op = true := by simp [Raadsreactie.afgerond]

/-! ## De toestemming van de raad (lid 4) -/

/-- Het besluit van de raad over de toestemming. -/
@[artikel "1" 4, artikel "40" 4, artikel "50" 4, artikel "51" 4, artikel "61" 4, artikel "73" 4, artikel "83" 4, artikel "124" 4]
inductive Toestemming where
  | verleend
  | onthouden (strijdMetRecht strijdMetAlgemeenBelang : Bool)
  | geenBesluit
  deriving DecidableEq, Repr

/-- Lid 4: "De toestemming kan slechts worden onthouden wegens strijd met het recht of het algemeen belang." -/
@[artikel "1" 4, artikel "40" 4, artikel "50" 4, artikel "51" 4, artikel "61" 4, artikel "73" 4, artikel "83" 4, artikel "124" 4]
def Toestemming.rechtmatig : Toestemming → Bool
  | .onthouden recht belang => recht || belang
  | _ => true

/-- Lid 4: mag dit orgaan de regeling treffen, wijzigen, eraan toetreden of eruit stappen? College en voorzitter alleen met toestemming van hun eigen raad, ook als die zelf meedoet. -/
@[artikel "1" 4, artikel "40" 4, artikel "50" 4, artikel "51" 4, artikel "61" 4, artikel "73" 4, artikel "83" 4, artikel "124" 4]
def Orgaan.magTreffen (o : Orgaan) (wat : Handeling) (t : Toestemming) : Bool := o == .vertegenwoordiging || !wat.alsTreffen || t == .verleend

/-- **Zonder ja van de raad kan een college niet in en niet uit een regeling.** Ook een raad die zwijgt of onrechtmatig weigert, houdt het tegen. -/
theorem toestemming_nodig (o : Orgaan) (ho : o ≠ .vertegenwoordiging) (r b : Bool) :
    [Handeling.treffen, .wijzigen, .toetreden, .uittreden].all (fun w => !o.magTreffen w (.onthouden r b) && !o.magTreffen w .geenBesluit && o.magTreffen w .verleend) = true := by
  cases o <;> simp_all [Orgaan.magTreffen, Handeling.alsTreffen]

/-- **Opheffen kan het college zonder de raad.** Lid 5 noemt het niet, terwijl art. 9 en 26 lid 4 opheffing naast de andere handelingen zetten. -/
theorem opheffen_zonderRaad (o : Orgaan) (t : Toestemming) (h : Hoofdstuk) (p : Partijen) : o.magTreffen .opheffen t = true ∧ ontwerpToezenden h p .opheffen = false := by
  cases o <;> simp [Orgaan.magTreffen, Handeling.alsTreffen, ontwerpToezenden]

/-- De raad heeft zelf geen toestemming nodig; weigeren mag hij alleen met een van de twee redenen. -/
theorem toestemming_redenen (w : Handeling) (t : Toestemming) (r b : Bool) : Orgaan.vertegenwoordiging.magTreffen w t = true ∧
    (Toestemming.onthouden r b).rechtmatig = (r || b) ∧ Toestemming.verleend.rechtmatig = true := by simp [Orgaan.magTreffen, Toestemming.rechtmatig]

/-! ## Bevoegdheden erbij (art. 10 lid 2) -/

/-- Art. 10 lid 2, tweede zin: wie de overgedragen bevoegdheden verandert, op grond van een bepaling in de regeling. -/
@[artikel "10" 2]
structure Bevoegdheidswijziging where
  /-- De regeling regelt hoe verandering kan worden gebracht. -/
  inRegelingGeregeld : Bool
  /-- Het bestuur van het samenwerkingsverband besluit het zelf. -/
  doorEigenBestuur : Bool
  uitbreiding : Bool
  deriving DecidableEq, Repr

/-- Art. 10 lid 2: mag het? Het eigen bestuur kan zijn bevoegdheden inperken, niet uitbreiden. -/
@[artikel "10" 2]
def Bevoegdheidswijziging.toegestaan (w : Bevoegdheidswijziging) : Bool := w.inRegelingGeregeld && !(w.doorEigenBestuur && w.uitbreiding)

/-- **Een samenwerkingsverband kan zichzelf geen macht geven**, wat de regeling ook zegt. De deelnemers kunnen dat wel. -/
theorem bevoegdheid_nietZelfUitbreiden (g : Bool) : (Bevoegdheidswijziging.mk g true true).toegestaan = false ∧ (Bevoegdheidswijziging.mk g false true).toegestaan = g ∧
    (Bevoegdheidswijziging.mk g true false).toegestaan = g := by cases g <;> decide

/-! ## Ombudsman (art. 10 lid 4) -/

/-- Art. 10 lid 4: over een samenwerkingsverband met een eigen bestuur klaagt men bij de ombudsman van een deelnemer als de regeling hem aanwijst, en anders bij de Nationale ombudsman. Bij een
centrumgemeente gaat het om die gemeente zelf; daarover zegt dit lid niets. -/
@[artikel "10" 4]
def ombudsmanVan (aangewezenVanDeelnemer : Bool) : Awb.Ombudsman := if aangewezenVanDeelnemer then .decentraal else .nationaal

vereist WetNationaleOmbudsman art "1a" voor ombudsmanVan omdat "de Nationale ombudsman als de regeling niemand aanwijst"
vereist Provinciewet art "79q" lid 1 voor ombudsmanVan omdat "de provinciale ombudsman (art. 41, 52, 74 en 84 lid 1 onder a)"
vereist Waterschapswet art "51b" lid 1 voor ombudsmanVan omdat "de ombudsman van het waterschap (art. 50a lid 1, 62, 74 lid 1 en 84 lid 1, onder a)"
vereist WetOpenbareLichamenBES art "107" lid 1 voor ombudsmanVan omdat "de ombudsman in Caribisch Nederland (art. 126 onder b)"

/-- Art. 10 lid 4, slot: de regeling moet naar de Nationale ombudsman als zij een eigen ombudsman aanwijst of die aanwijzing beëindigt. -/
@[artikel "10" 4]
def naarNationaleOmbudsman (voorheen nu : Awb.Ombudsman) : Bool := voorheen != nu

/-- Een aanwijzing, en later het einde ervan, moet de Nationale ombudsman weten; als er niets verandert, hoeft het niet. -/
theorem ombudsman_melden : naarNationaleOmbudsman (ombudsmanVan false) (ombudsmanVan true) = true ∧ naarNationaleOmbudsman (ombudsmanVan true) (ombudsmanVan false) = true ∧
    ∀ a, naarNationaleOmbudsman (ombudsmanVan a) (ombudsmanVan a) = false := by decide

/-! ## Zienswijzen en inspraak bij besluiten (art. 10 lid 5–8) -/

/-- Een besluit van het samenwerkingsverband waarover raden vooraf hun mening willen geven. -/
@[artikel "10" 5, artikel "10" 6]
structure VoorgenomenBesluit where
  /-- De regeling noemt dit soort besluit. -/
  inRegelingGenoemd : Bool
  /-- Het stelt de begroting vast of wijzigt haar (art. 35 kent daarvoor een eigen procedure). -/
  begroting : Bool := false
  /-- Het wordt voorbereid met afdeling 3.4 Awb. -/
  afdeling3_4 : Bool := false
  /-- De raden is schriftelijk en gemotiveerd verteld wat met hun zienswijze gebeurt. -/
  radenBericht : Bool := false
  /-- Hetzelfde aan het algemeen bestuur. -/
  algemeenBestuurBericht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10 lid 5: kunnen de raden op grond van de regeling een zienswijze geven? -/
@[artikel "10" 5]
def VoorgenomenBesluit.zienswijzeMogelijk (b : VoorgenomenBesluit) : Bool := b.inRegelingGenoemd && !b.begroting && !b.afdeling3_4

/-- Art. 10 lid 6: kan het besluit worden genomen nadat een zienswijze is gegeven? Eerst hoort elke raad het oordeel daarover, en het algemeen bestuur ook als dat zelf besluit. -/
@[artikel "10" 6]
def VoorgenomenBesluit.magNemen (b : VoorgenomenBesluit) (zienswijzeGegeven doorAlgemeenBestuur : Bool) : Bool :=
  !(b.zienswijzeMogelijk && zienswijzeGegeven) || (b.radenBericht && (!doorAlgemeenBestuur || b.algemeenBestuurBericht))

/-- Elke uitzondering telt, en zonder antwoord aan de raden komt er geen besluit. -/
theorem zienswijze_elkeEis (r a : Bool) : let b : VoorgenomenBesluit := ⟨true, false, false, r, a⟩
    b.zienswijzeMogelijk = true ∧ { b with inRegelingGenoemd := false }.zienswijzeMogelijk = false ∧ { b with begroting := true }.zienswijzeMogelijk = false ∧
    { b with afdeling3_4 := true }.zienswijzeMogelijk = false ∧ b.magNemen true true = (r && a) ∧ b.magNemen true false = r ∧ b.magNemen false true = true := by cases r <;> cases a <;> decide

/-- Art. 10 lid 8 met art. 3:10 Awb: de inspraak van ingezetenen loopt via afdeling 3.4 Awb, "voor zover in de regeling niet anders is bepaald". -/
@[artikel "10" 8]
def inspraakViaAfdeling3_4 (regelingBepaaltAnders : Bool) : Bool := Awb.art3_10_vanToepassing (!regelingBepaaltAnders) false false

/-- **Zegt de regeling niets, dan kan iedere belanghebbende zes weken lang reageren** (art. 3:15 en 3:16 Awb). -/
theorem inspraak_standaard : inspraakViaAfdeling3_4 false = true ∧ inspraakViaAfdeling3_4 true = false ∧ Awb.art3_16_lid1_weken none = 6 ∧ Awb.art3_15_magZienswijze true false = true := by decide

/-! ## Medewerking en vrijstelling (art. 10a en 11) -/

/-- Een deelnemer die een besluit van het samenwerkingsverband niet uitvoert (art. 10a). -/
@[artikel "10a" 1, artikel "10a" 2, artikel "10a" 3]
structure Medewerking where
  vorm : Vorm
  /-- Lid 1: het besluit hoort bij de overgedragen bevoegdheden. -/
  overgedragenBevoegdheid : Bool
  /-- Lid 2: naar het oordeel van het bestuur werkt de deelnemer niet of niet genoeg mee. -/
  schietTekort : Bool
  /-- Lid 3: de deelnemer is van het voornemen in kennis gesteld. -/
  voornemenGemeld : Bool
  deriving DecidableEq, Repr

/-- Art. 10a lid 1: de deelnemer moet meewerken. -/
@[artikel "10a" 1]
def Medewerking.plicht (m : Medewerking) : Bool := m.vorm.eigenBestuur && m.overgedragenBevoegdheid

/-- Art. 10a lid 2 en 3: kan het samenwerkingsverband het besluit zelf uitvoeren, namens en op kosten van de deelnemer? -/
@[artikel "10a" 2, artikel "10a" 3]
def Medewerking.magZelfUitvoeren (m : Medewerking) : Bool := m.plicht && m.schietTekort && m.voornemenGemeld

/-- **Eerst melden, dan pas ingrijpen.** Elke voorwaarde telt; bij een centrumgemeente bestaat deze weg niet. -/
theorem medewerking_elkeEis (v : Vorm) (a b c : Bool) : (Medewerking.mk v a b c).magZelfUitvoeren = (v.eigenBestuur && a && b && c) ∧ (Medewerking.mk .centrum true true true).plicht = false := by
  cases a <;> cases b <;> cases c <;> cases v <;> decide

/-- Art. 11: de regeling stelt een deelnemer tijdelijk vrij van rechten en plichten. `termijn`: van en tot en met. -/
@[artikel "11"]
def vrijgesteld (termijn : Option (Dag × Dag)) (d : Dag) : Bool := termijn.any fun (van, totEnMet) => decide (van ≤ d) && decide (d ≤ totEnMet)

/-- Een vrijstelling houdt op; zonder termijn is er geen. -/
theorem vrijgesteld_tijdelijk (d : Dag) : ([4, 5, 9, 10].map (vrijgesteld (some (5, 9)))) = [false, true, true, false] ∧ vrijgesteld none d = false := ⟨by decide, rfl⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
