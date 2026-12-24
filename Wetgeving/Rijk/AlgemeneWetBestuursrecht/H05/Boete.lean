import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.AlgemeneBepalingen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Procesverbaal

/-!
# Awb, titel 5.4 (art. 5:40–5:54): bestuurlijke boete

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Bedragen zijn hele euro's.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-! ## Afdeling 5.4.1: algemene bepalingen -/

/-- Een maatregel, voor zover art. 5:40 en 5:54 haar onderscheiden. -/
@[artikel "5:40", artikel "5:54"]
inductive Art5_40_Maatregel where
  /-- Art. 5:40 lid 1: bestraffend, met een onvoorwaardelijke verplichting tot betaling van een geldsom. -/
  | boete
  /-- Art. 5:40 lid 2: intrekking of wijziging van een aanspraak op financiële middelen, ook als die straft. -/
  | intrekkingFinancieleAanspraak
  /-- Een andere bestraffende sanctie. `aangewezen`: een wettelijk voorschrift verklaart titel 5.4 van toepassing (art.
  5:54). -/
  | andereBestraffende (aangewezen : Bool)
  | herstelsanctie
  deriving DecidableEq, Repr

/-- Art. 5:40 en 5:54: titel 5.4 geldt, eventueel overeenkomstig. -/
@[artikel "5:40" 1, artikel "5:40" 2, artikel "5:54"]
def titel5_4_geldt : Art5_40_Maatregel → Bool
  | .boete => true
  | .andereBestraffende aangewezen => aangewezen
  | .intrekkingFinancieleAanspraak | .herstelsanctie => false

/-- Het contact met het Openbaar Ministerie over de gedraging (art. 5:44 lid 2 en 3). -/
@[artikel "5:44"]
structure Art5_44_Strafrecht where
  /-- Lid 2: de gedraging is ook een strafbaar feit. -/
  strafbaarFeit : Bool
  /-- Lid 2: bij wettelijk voorschrift of afspraak met het OM kan voorlegging achterwege blijven. -/
  voorleggingHoeftNiet : Bool := false
  voorgelegd : Option Dag := none
  /-- Lid 3 onder a: de officier van justitie laat weten niet te vervolgen. -/
  zietAfVanVervolging : Option Dag := none
  /-- Lid 3 onder b: er kwam een (andere) reactie, op deze dag. -/
  andereReactie : Option Dag := none
  /-- Lid 1: het onderzoek ter terechtzitting is begonnen of er is een strafbeschikking. -/
  vervolgd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:44 lid 2: de gedraging moet aan de officier van justitie worden voorgelegd. -/
@[artikel "5:44" 2]
def Art5_44_Strafrecht.moetVoorleggen (s : Art5_44_Strafrecht) : Bool := s.strafbaarFeit && !s.voorleggingHoeftNiet

/-- Art. 5:44 lid 3: de dag vanaf wanneer het bestuursorgaan na voorlegging een boete kan opleggen, of `none` als dat
(nog) niet kan: bij een sepot meteen, en zonder tijdige reactie als dertien weken voorbij zijn. -/
@[artikel "5:44" 3]
def Art5_44_Strafrecht.bevoegdVanaf (s : Art5_44_Strafrecht) : Option Dag :=
  match s.voorgelegd, s.zietAfVanVervolging with
  | none, _ => none
  | some _, some d => some d
  | some v, none => if s.andereReactie.any (· ≤ v + weken 13) then none else some (v + weken 13 + 1)

/-- Art. 5:44: het strafrecht staat op dag `nu` niet in de weg. -/
@[artikel "5:44" 1, artikel "5:44" 2, artikel "5:44" 3]
def Art5_44_Strafrecht.vrij (s : Art5_44_Strafrecht) (nu : Dag) : Bool :=
  !s.vervolgd && (!s.moetVoorleggen || s.bevoegdVanaf.any (· ≤ nu))

/-- Art. 5:53 lid 1: de zwaardere procedure geldt als een boete van meer dan € 340 kan worden opgelegd, tenzij een
wettelijk voorschrift anders bepaalt. Het gaat om het maximum voor de overtreding, niet om de boete die volgt. -/
@[artikel "5:53" 1]
def art5_53_geldt (maximum : Nat) (andersBepaald : Bool := false) : Bool := decide (340 < maximum) && !andersBepaald

/-- Art. 5:45 lid 1 en 2: na hoeveel jaar de bevoegdheid vervalt. -/
@[artikel "5:45" 1, artikel "5:45" 2]
def art5_45_jaren (zwaar : Bool) : Nat := if zwaar then 5 else 3

/-- De vervaltermijn van art. 5:45. -/
@[artikel "5:45"]
structure Art5_45_Feiten where
  overtreding : Dag
  /-- De uitkomst van `art5_53_geldt`. -/
  zwaar : Bool
  /-- Lid 3: bezwaar of beroep tegen de boete, met de dag waarop onherroepelijk is beslist. -/
  procedure : Option (Dag × Option Dag) := none
  deriving DecidableEq, Repr

/-- Art. 5:45: de bevoegdheid om te beboeten bestaat nog op dag `nu`. Tijdens bezwaar en beroep staat de klok stil,
zodat het bestuursorgaan na een vernietiging nog een nieuwe boete kan opleggen. -/
@[artikel "5:45" 1, artikel "5:45" 2, artikel "5:45" 3]
def Art5_45_Feiten.bevoegd (f : Art5_45_Feiten) (nu : Dag) : Bool :=
  let einde := jarenLater f.overtreding (art5_45_jaren f.zwaar)
  match f.procedure with
  | none => decide (nu ≤ einde)
  | some (start, eind) =>
    if einde < start then false
    else decide (nu ≤ einde + (match eind with | none => nu - start | some e => min nu e - start))

/-- De feiten voor het opleggen van een boete. -/
@[artikel "5:41", artikel "5:42", artikel "5:43"]
structure Boetefeiten where
  /-- De uitkomst van `art5_4_7_magOpleggen .bestraffendeSanctie`. -/
  sanctieMogelijk : Bool
  /-- Art. 5:41: de overtreding is de overtreder te verwijten (oordeel). -/
  verwijtbaar : Bool
  /-- Art. 5:42 lid 1. -/
  overleden : Bool := false
  /-- Art. 5:43: voor dezelfde overtreding is al een boete opgelegd. -/
  eerderBeboet : Bool := false
  /-- Art. 5:43 met 5:50 lid 2 onder a: er is meegedeeld dat er geen boete komt. -/
  meegedeeldGeenBoete : Bool := false
  strafrecht : Art5_44_Strafrecht
  termijn : Art5_45_Feiten
  deriving DecidableEq, Repr

/-- Art. 5:41–5:45: op dag `nu` mag een bestuurlijke boete worden opgelegd. -/
@[artikel "5:41", artikel "5:42" 1, artikel "5:43", artikel "5:44", artikel "5:45"]
def Boetefeiten.magBeboeten (f : Boetefeiten) (nu : Dag) : Bool :=
  f.sanctieMogelijk && f.verwijtbaar && !f.overleden && !f.eerderBeboet && !f.meegedeeldGeenBoete &&
    f.strafrecht.vrij nu && f.termijn.bevoegd nu

/-- Niemand wordt twee keer voor dezelfde overtreding beboet, en ook niet nadat is gezegd dat er geen boete komt. -/
theorem art5_43_nietTweemaal (f : Boetefeiten) (nu : Dag)
    (h : f.eerderBeboet = true ∨ f.meegedeeldGeenBoete = true) : f.magBeboeten nu = false := by
  rcases h with h | h <;> simp [Boetefeiten.magBeboeten, h]

/-- Een opgelegde boete, met wat haar nog kan doen vervallen (art. 5:42 lid 2 en 5:47). -/
@[artikel "5:42" 2, artikel "5:47"]
structure OpgelegdeBoete where
  bedrag : Nat
  betaald : Nat := 0
  onherroepelijk : Option Dag := none
  overleden : Option Dag := none
  /-- Art. 5:47: een beklag bij het gerechtshof over het niet vervolgen van hetzelfde feit (art. 12 Sv). -/
  beklag : Option WetboekVanStrafvordering.Beklag := none
  deriving DecidableEq, Repr

/-- Art. 5:47: het gerechtshof beveelt op dat beklag vervolging (art. 12i Sv). -/
@[artikel "5:47"]
def OpgelegdeBoete.vervolgingBevolen (b : OpgelegdeBoete) : Bool := b.beklag.any (·.uitkomst == .bevelVervolging)

/-- Art. 5:42 lid 2 en 5:47: wat er van de boete overblijft. Was zij bij het overlijden nog niet onherroepelijk, dan
vervalt zij helemaal, ook het betaalde deel. Was zij dat wel, dan vervalt alleen wat nog niet was betaald. -/
@[artikel "5:42" 2, artikel "5:47"]
def OpgelegdeBoete.resterend (b : OpgelegdeBoete) : Nat :=
  if b.vervolgingBevolen then 0
  else match b.overleden with
    | none => b.bedrag
    | some d => if b.onherroepelijk.any (· ≤ d) then min b.bedrag b.betaald else 0

/-- Erfgenamen hoeven nooit nog iets te betalen. -/
theorem art5_42_lid2_erfgenamen (b : OpgelegdeBoete) (d : Dag) (h : b.overleden = some d) :
    b.resterend ≤ b.betaald := by
  unfold OpgelegdeBoete.resterend
  rw [h]; split
  · exact Nat.zero_le _
  · dsimp only; split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _

/-- Hoe de hoogte van de boete is geregeld (art. 5:46). -/
@[artikel "5:46"]
inductive Boetehoogte where
  /-- Lid 2: het bestuursorgaan stemt af op ernst, verwijtbaarheid en zo nodig omstandigheden; het passende bedrag. -/
  | afgestemd (passend : Nat)
  /-- Lid 3: bij wettelijk voorschrift vastgesteld. `lager`: de overtreder maakt aannemelijk dat het bedrag door
  bijzondere omstandigheden te hoog is; het bedrag dat dan past. -/
  | vastgesteld (bedrag : Nat) (lager : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 5:46 lid 1–3: het op te leggen bedrag, nooit meer dan het maximum dat de wet voor de overtreding noemt. -/
@[artikel "5:46" 1, artikel "5:46" 2, artikel "5:46" 3]
def Boetehoogte.bedrag (maximum : Nat) : Boetehoogte → Nat
  | .afgestemd p => min maximum p
  | .vastgesteld b lager => min maximum (min b (lager.getD b))

theorem art5_46_lid1_maximum (m : Nat) (h : Boetehoogte) : h.bedrag m ≤ m := by
  cases h <;> exact Nat.min_le_left _ _

/-- Art. 5:46 lid 4: na een wijziging van de regels geldt de voor de overtreder gunstigste bepaling (art. 1 lid 2 Sr).
-/
@[artikel "5:46" 4]
def art5_46_lid4_toepasselijk (maximum : Nat) (oud nieuw : Boetehoogte) (gewijzigdNaOvertreding : Bool) : Boetehoogte :=
  WetboekVanStrafrecht.art1_lid2_toepasselijk (·.bedrag maximum) oud nieuw gewijzigdNaOvertreding

/-! ## Afdeling 5.4.2: de procedure -/

/-- Het rapport van de overtreding (art. 5:48). -/
@[artikel "5:48"]
structure Boeterapport where
  dagtekening : Option Dag
  /-- Lid 1: opgemaakt door het bestuursorgaan of een voor de overtreding bevoegde toezichthouder. -/
  bevoegdOpgemaakt : Bool
  /-- Lid 2 onder a. -/
  naamOvertreder : Bool
  /-- Lid 2 onder b en c: dezelfde inhoud als art. 5:9 voor de beschikking eist. -/
  overtreding : Art5_9_Vermelding
  /-- Lid 4: het is een proces-verbaal als bedoeld in art. 152 Sv, dat in de plaats van het rapport treedt. -/
  procesVerbaal : Option WetboekVanStrafvordering.Procesverbaal := none
  deriving DecidableEq, Repr

/-- Art. 5:48 lid 1, 2 en 4: het rapport voldoet, of een proces-verbaal neemt zijn plaats in. Dat moet dan van een
opsporingsambtenaar zijn (art. 152 Sv); de vormeisen van art. 5:48 lid 2 gelden er niet voor. -/
@[artikel "5:48" 1, artikel "5:48" 2, artikel "5:48" 4]
def Boeterapport.voldoet (r : Boeterapport) : Bool :=
  r.procesVerbaal.any (·.doorOpsporingsambtenaar) || (r.bevoegdOpgemaakt && r.dagtekening.isSome && r.naamOvertreder && r.overtreding.volledig)

/-- De procedure die tot de boete leidde (art. 5:48–5:53). -/
@[artikel "5:49", artikel "5:50", artikel "5:53"]
structure Boeteprocedure where
  rapport : Option Boeterapport := none
  /-- Art. 5:48 lid 3: de dag waarop de overtreder het afschrift kreeg. -/
  afschrift : Option Dag := none
  /-- De overtreder is uitgenodigd om zijn zienswijze te geven, op deze dag. -/
  uitnodiging : Option Dag := none
  /-- Art. 5:49 lid 1: hij vroeg om inzage; kreeg hij die ook? -/
  inzageGevraagd : Bool := false
  inzageGegeven : Bool := false
  /-- Art. 5:49 lid 2 en 5:50 lid 1 onder b: de verdediging vergt vertaling of een tolk (oordeel). -/
  taalhulpNodig : Bool := false
  /-- Gegevens zoveel mogelijk meegedeeld in een begrijpelijke taal. -/
  begrijpelijkeTaal : Bool := false
  tolk : Bool := false
  /-- Afdeling 4.1.2 eist dat de overtreder wordt gehoord (`art4_8_horen` zonder uitzondering). -/
  horenVolgensAfdeling4_1_2 : Bool := false
  boeteBekendgemaakt : Dag
  /-- Art. 5:52, met art. 5:9. -/
  naamInBeschikking : Bool
  bedragInBeschikking : Bool
  overtredingInBeschikking : Art5_9_Vermelding
  deriving DecidableEq, Repr

/-- Art. 5:53 lid 2: het rapport is er als dat moet, en voldoet dan. -/
@[artikel "5:48", artikel "5:53" 2]
def Boeteprocedure.rapportInOrde (zwaar : Bool) (p : Boeteprocedure) : Bool :=
  match p.rapport with
  | none => !zwaar
  | some r => r.voldoet && p.afschrift.any (· ≤ p.boeteBekendgemaakt)

/-- Art. 5:49, 5:50 lid 1 en 5:53 lid 3: de rechten van de verdediging zijn gerespecteerd. Wie wordt uitgenodigd voor
een zienswijze, heeft het rapport dan al of krijgt het erbij. -/
@[artikel "5:49" 1, artikel "5:49" 2, artikel "5:50" 1, artikel "5:53" 3]
def Boeteprocedure.verdedigingInOrde (zwaar : Bool) (p : Boeteprocedure) : Bool :=
  (!p.inzageGevraagd || p.inzageGegeven) && (!p.taalhulpNodig || p.begrijpelijkeTaal) &&
  (!(zwaar || p.horenVolgensAfdeling4_1_2) || p.uitnodiging.isSome) &&
  (match p.uitnodiging with
    | none => true
    | some u => (p.rapport.isNone || p.afschrift.any (· ≤ u)) && (!p.taalhulpNodig || p.tolk))

/-- Art. 5:52, met art. 5:9: de boetebeschikking vermeldt naam, bedrag en overtreding. -/
@[artikel "5:52"]
def Boeteprocedure.beschikkingInOrde (p : Boeteprocedure) : Bool :=
  p.naamInBeschikking && p.bedragInBeschikking && p.overtredingInBeschikking.volledig

/-- Afdeling 5.4.2: de procedure voldoet. `zwaar` is de uitkomst van `art5_53_geldt`. -/
@[artikel "5:48", artikel "5:49", artikel "5:50", artikel "5:52", artikel "5:53"]
def afdeling5_4_2_voldaan (zwaar : Bool) (p : Boeteprocedure) : Bool :=
  p.rapportInOrde zwaar && p.verdedigingInOrde zwaar && p.beschikkingInOrde

/-- Boven de € 340 kan een boete niet zonder rapport, en ook niet zonder gelegenheid voor een zienswijze. -/
theorem art5_53_rapportEnZienswijze (p : Boeteprocedure) (h : afdeling5_4_2_voldaan true p = true) :
    p.rapport.isSome = true ∧ p.uitnodiging.isSome = true := by
  simp only [afdeling5_4_2_voldaan, Boeteprocedure.rapportInOrde, Boeteprocedure.verdedigingInOrde,
    Bool.and_eq_true] at h
  constructor
  · cases hr : p.rapport <;> simp_all
  · cases hu : p.uitnodiging <;> simp_all

/-- Wat het bestuursorgaan na de zienswijze beslist (art. 5:50 lid 2). -/
@[artikel "5:50" 2]
inductive Art5_50_Vervolg where
  /-- a: geen boete. -/
  | geenBoete
  /-- b: alsnog naar de officier van justitie. -/
  | naarOfficier
  | welBoete
  deriving DecidableEq, Repr

/-- Art. 5:50 lid 2: hierover krijgt de overtreder een schriftelijke mededeling. Een boete zelf wordt als beschikking
bekendgemaakt. -/
@[artikel "5:50" 2]
def Art5_50_Vervolg.mededelingNodig : Art5_50_Vervolg → Bool
  | .geenBoete | .naarOfficier => true
  | .welBoete => false

/-- Art. 5:51: de laatste dag om over de boete te beslissen: dertien weken na de dagtekening van het rapport, verlengd
met de dagen tussen voorlegging aan het OM en het herleven van de bevoegdheid. `none` als die bevoegdheid nog niet is
herleefd. De termijn is langer dan twaalf weken, dus de Algemene termijnenwet verschuift haar niet. De wet verbindt aan
overschrijding geen gevolg. -/
@[artikel "5:51" 1, artikel "5:51" 2]
def art5_51_uitersteDag (dagtekening : Dag) (s : Art5_44_Strafrecht) : Option Dag :=
  match s.voorgelegd with
  | none => some (dagtekening + weken 13)
  | some v => s.bevoegdVanaf.map fun b => dagtekening + weken 13 + (b - v)

/-- Rapport van 1 maart 2024, op 8 maart voorgelegd en geen reactie: de bevoegdheid herleeft op 8 juni en er moet
uiterlijk op 31 augustus zijn beslist. -/
example :
    let s : Art5_44_Strafrecht := { strafbaarFeit := true, voorgelegd := some (Datum.nr ⟨2024, 3, 8⟩) }
    s.bevoegdVanaf.map Kalender.datumVan = some ⟨2024, 6, 8⟩ ∧
      (art5_51_uitersteDag (Datum.nr ⟨2024, 3, 1⟩) s).map Kalender.datumVan = some ⟨2024, 8, 31⟩ := by
  set_option maxRecDepth 8000 in decide

end Wetgeving.Awb
