import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorlopigeVoorziening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Raadsman

/-!
# Wet tijdelijk huisverbod, art. 2, 5, 6, 8, 9 en 13

Bron: BWBR0024649, toestand 1 juli 2020 (`BWBR0024649_2020-07-01_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0024649/2024-02-09>

Art. 151d lid 3 Gemeentewet verklaart deze artikelen grotendeels van overeenkomstige toepassing op het
aanwezigheidsverbod bij woonoverlast.

Keuzes:
* Een periode van tien dagen eindigt op hetzelfde uur van de tiende dag na het opleggen; het model rekent
  in hele dagen. De andere lezing, waarbij de dag van opleggen als eerste dag telt, geeft een dag minder.
* Art. 13 sluit de Algemene termijnenwet alleen uit voor de duur van het verbod. Voor de termijn van drie
  dagen om te horen (art. 6) geldt die wet dus wel.
* "Ernstig en onmiddellijk gevaar", "ernstig vermoeden" en "zich voortzet" zijn oordelen en dus invoer.
-/

namespace Wetgeving.WetTijdelijkHuisverbod

/-! ## Art. 2: het verbod -/

/-- Art. 2 lid 1: de grond, voor personen die met hem in de woning wonen of daar anders dan incidenteel
verblijven. -/
@[artikel "2" 1]
inductive Art2_Grond where
  | ernstigEnOnmiddellijkGevaar
  | ernstigVermoeden
  deriving DecidableEq, Repr

/-- Art. 2 lid 4: wat het huisverbod in ieder geval bevat. -/
@[artikel "2" 4]
structure Art2_Lid4_Inhoud where
  /-- a: de plaats en de duur waarvoor het geldt. -/
  plaatsEnDuur : Bool
  /-- b: de feiten en omstandigheden die aanleiding gaven. -/
  feiten : Bool
  /-- c: de namen van de personen met wie geen contact mag worden opgenomen. -/
  contactpersonen : Bool
  deriving DecidableEq, Repr

/-- Art. 2 lid 4 onder a en b. Art. 151d lid 3 Gemeentewet verwijst alleen naar deze twee. -/
@[artikel "2" 4]
def Art2_Lid4_Inhoud.a_b (i : Art2_Lid4_Inhoud) : Bool := i.plaatsEnDuur && i.feiten

@[artikel "2" 4]
def Art2_Lid4_Inhoud.volledig (i : Art2_Lid4_Inhoud) : Bool := i.a_b && i.contactpersonen

/-- Art. 2 lid 1: de duur van het verbod, in dagen. -/
@[artikel "2" 1]
def art2_lid1_dagen : Nat := 10

/-- Art. 9 lid 1: verlengd duurt het ten hoogste vier weken nadat het is opgelegd. -/
@[artikel "9" 1]
def art9_lid1_maximumDagen : Nat := weken 4

/-- **Koppelpunt art. 151d lid 3 Gemeentewet.** Art. 2 lid 1 en 9 lid 1: een toegestane looptijd in dagen,
gerekend vanaf het opleggen. -/
@[artikel "2" 1, artikel "9" 1]
def looptijdToegestaan (dagen : Nat) (verlengd : Bool) : Bool :=
  if verlengd then decide (art2_lid1_dagen ≤ dagen) && decide (dagen ≤ art9_lid1_maximumDagen)
  else decide (dagen = art2_lid1_dagen)

/-- Art. 13: de termijnen waarover het artikel gaat. -/
@[artikel "13"]
inductive Termijn where
  /-- Art. 2 lid 1: de tien dagen. -/
  | art2_lid1
  /-- Art. 9 lid 1: de vier weken. -/
  | art9_lid1
  /-- Elke andere termijn van deze wet. -/
  | andere
  deriving DecidableEq, Repr

@[artikel "13"]
def art13_termijnenwetGeldt : Termijn → Bool
  | .art2_lid1 | .art9_lid1 => false
  | .andere => true

/-- De laatste dag van een termijn van deze wet. Alleen waar art. 13 de Algemene termijnenwet niet uitsluit,
schuift een einde in het weekend op. -/
@[artikel "13"]
def einddag (t : Termijn) (begin : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) (dagen : Nat) : Dag :=
  if art13_termijnenwetGeldt t then (AlgemeneTermijnenwet.einddag begin duur).getD (begin + dagen)
  else begin + dagen

/-- Art. 2 lid 1, 9 lid 1 en 13: de dag waarop een verbod van `dagen` dagen eindigt. -/
@[artikel "2" 1, artikel "9" 1, artikel "13"]
def einde (opgelegd : Dag) (dagen : Nat) (verlengd : Bool) : Dag :=
  einddag (if verlengd then .art9_lid1 else .art2_lid1) opgelegd (.dagen dagen) dagen

/-- Een huisverbod zoals het is opgelegd. -/
@[artikel "2"]
structure Huisverbod where
  opgelegd : Datum
  geboren : Datum
  /-- Meerderjarig verklaard met toepassing van art. 1:253ha BW. -/
  meerderjarigVerklaard : Bool := false
  grond : Option Art2_Grond
  /-- Lid 3: wegens (een ernstig vermoeden van) kindermishandeling. -/
  wegensKindermishandeling : Bool := false
  /-- Lid 3: overleg met de Veilig Thuis-organisatie. -/
  overlegVeiligThuis : Bool := false
  inhoud : Art2_Lid4_Inhoud
  /-- Lid 7: vooraf op schrift gesteld. -/
  schriftelijk : Bool := true
  /-- Lid 7: zo spoedeisend dat het mondeling is aangezegd; alsnog spoedig op schrift en bekendgemaakt. -/
  spoedMondeling : Bool := false
  dagen : Nat := 10
  /-- Art. 9 lid 1: verlengd, omdat de dreiging of het ernstige vermoeden zich voortzet. -/
  verlengd : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 151d lid 3 Gemeentewet.** Art. 2 lid 2: alleen aan een meerderjarige. -/
@[artikel "2" 2]
def art2_lid2_meerderjarig (geboren opgelegd : Datum) (meerderjarigVerklaard : Bool := false) : Bool :=
  !BurgerlijkWetboek.art1_233_minderjarig geboren opgelegd meerderjarigVerklaard

/-- Art. 2 lid 1–4 en 7 en art. 9 lid 1: de burgemeester kan dit huisverbod opleggen. -/
@[artikel "2", artikel "9"]
def Huisverbod.rechtmatig (h : Huisverbod) : Bool :=
  h.grond.isSome && art2_lid2_meerderjarig h.geboren h.opgelegd h.meerderjarigVerklaard &&
    (!h.wegensKindermishandeling || h.overlegVeiligThuis) && h.inhoud.volledig &&
    (h.schriftelijk || h.spoedMondeling) && looptijdToegestaan h.dagen h.verlengd

/-- Art. 2 lid 6: zijn bereikbaarheid meteen doorgeven of binnen 24 uur na het opleggen. -/
@[artikel "2" 6]
def art2_lid6_opTijd (urenNaOpleggen : Nat) : Bool := decide (urenNaOpleggen ≤ 24)

/-- Art. 2 lid 9: in ieder geval intrekken kan als hij hulp heeft aanvaard, de aangewezen instantie dat
bevestigt en hij de hulp aan huisgenoten niet belemmert en daaraan meewerkt. -/
@[artikel "2" 9]
def art2_lid9_kanIntrekken (hulpAanvaard bevestigd belemmertNietEnWerktMee : Bool) : Bool :=
  hulpAanvaard && bevestigd && belemmertNietEnWerktMee

/-! ## Art. 5: rechtsbijstand -/

/-- Art. 5 lid 1: de burgemeester meldt de raad voor rechtsbijstand dat een raadsman nodig is. -/
@[artikel "5" 1]
def art5_lid1_meldenAanRaad (heeftRaadsman wenstDesgevraagd : Bool) : Bool :=
  !heeftRaadsman && wenstDesgevraagd

/-- Art. 5 lid 2 met art. 28 lid 1, 37 en 38 Sv: deze persoon kan als raadsman optreden, gekozen door
`kiezer`. Art. 5 lid 2 noemt ook art. 51 Sv, dat sinds 1 maart 2017 is vervallen (zie `BEVINDINGEN.md`). -/
@[artikel "5" 2]
def art5_lid2_raadsmanToegelaten (r : WetboekVanStrafvordering.Art37_Hoedanigheid)
    (kiezer : WetboekVanStrafvordering.Art38_Kiezer)
    (verhinderdWilTeUiten heeftVertegenwoordiger : Bool) : Bool :=
  WetboekVanStrafvordering.art28_lid1_rechtOpBijstand &&
    WetboekVanStrafvordering.art37_toegelaten r &&
    WetboekVanStrafvordering.art38_magKiezen verhinderdWilTeUiten heeftVertegenwoordiger kiezer

/-- Art. 5 lid 2 met art. 43 en 44 Sv: er wordt een andere raadsman aangewezen. -/
@[artikel "5" 2]
def art5_lid2_andereRaadsman (verhinderd waarnemingGeregeld nodig verzoek : Bool) : Bool :=
  WetboekVanStrafvordering.art44_anderAanwijzen verhinderd waarnemingGeregeld nodig verzoek

/-! ## Art. 6: voorlopige voorziening -/

/-- Art. 6 lid 1 onder a: hij wordt binnen drie dagen gehoord. -/
@[artikel "6" 1]
def art6_lid1_hoorDagen : Nat := 3

/-- **Koppelpunt art. 151d lid 3 Gemeentewet.** Art. 6 lid 1 en 3: de afwijkingen van art. 8:82 lid 1, 8:83
lid 1 en 8:84 lid 1 Awb. -/
@[artikel "6"]
def art6_regime : Awb.Voorzieningregime where
  griffierecht := false
  horen := .binnenDagen art6_lid1_hoorDagen
  uitspraak := .onmiddellijkNaHoren (some 24)

/-- Art. 6 lid 1 onder a met art. 13: de laatste dag om te horen. -/
@[artikel "6" 1]
def art6_lid1_uiterlijkHoren (verzoek : Dag) : Dag :=
  einddag .andere verzoek (.dagen art6_lid1_hoorDagen) art6_lid1_hoorDagen

/-- Art. 6 lid 2: ook wat er na het opleggen is gebeurd, telt bij de beoordeling. `na`: het feit deed zich
na het opleggen voor. -/
@[artikel "6" 2]
def art6_lid2_teltMee (_na : Bool) : Bool := true

/-! ## Art. 8: afschrift van de uitspraak -/

/-- Art. 8 lid 1: aan wie de griffier een afschrift zendt. -/
@[artikel "8" 1]
inductive Art8_Ontvanger where
  /-- a: partner of andere meerderjarige met wie hij het huishouden deelt. -/
  | huisgenoot
  /-- b: de politie van de gemeente. -/
  | politie
  /-- c: de Veilig Thuis-organisatie. -/
  | veiligThuis
  deriving DecidableEq, Repr

/-- Art. 8 lid 1: onder c alleen als er minderjarigen betrokken zijn. -/
@[artikel "8" 1]
def art8_lid1_ontvangt (minderjarigenBetrokken : Bool) : Art8_Ontvanger → Bool
  | .huisgenoot | .politie => true
  | .veiligThuis => minderjarigenBetrokken

/-- Art. 8 lid 1: de termijn na dagtekening. `none`: onverwijld, bij een uitspraak van de
voorzieningenrechter; anders twee weken, bij een uitspraak van de rechtbank. -/
@[artikel "8" 1]
def art8_lid1_termijnDagen (voorzieningenrechter : Bool) : Option Nat :=
  if voorzieningenrechter then none else some (weken 2)

/-! ## Gevolgen -/

/-- Een huisverbod duurt nooit langer dan 28 dagen. -/
theorem looptijd_hoogstens28 (n : Nat) (v : Bool) (h : looptijdToegestaan n v = true) : n ≤ 28 := by
  cases v
  · have : n = 10 := of_decide_eq_true h
    omega
  · simp only [looptijdToegestaan, ite_true, Bool.and_eq_true] at h
    exact of_decide_eq_true h.2

/-- Art. 13: het einde schuift nooit op, ook niet als het in een weekend valt. -/
theorem einde_schuiftNiet (o : Dag) (n : Nat) (v : Bool) : einde o n v = o + n := by
  cases v <;> rfl

/-- Een minderjarige kan geen huisverbod krijgen. -/
theorem art2_lid2_nietAanMinderjarige (h : Huisverbod)
    (m : BurgerlijkWetboek.art1_233_minderjarig h.geboren h.opgelegd h.meerderjarigVerklaard = true) :
    h.rechtmatig = false := by
  simp [Huisverbod.rechtmatig, art2_lid2_meerderjarig, m]

/-- Op donderdag 28 maart 2024 (de dag voor Goede Vrijdag) wordt om een voorziening gevraagd. De Algemene
termijnenwet verlengt de drie dagen dan tot woensdag 3 april: er moeten ten minste twee werkdagen in
zitten. -/
example : art6_lid1_uiterlijkHoren (Datum.nr ⟨2024, 3, 28⟩) = Datum.nr ⟨2024, 4, 3⟩ := by
  decide +kernel

/-- Vierentwintig uur om een adres door te geven, en geen uur langer. -/
theorem art2_lid6_etmaal (u : Nat) : art2_lid6_opTijd u = true ↔ u < 25 := by simp [art2_lid6_opTijd]; omega

/-- **Alleen ja zeggen tegen hulp is niet genoeg om eerder naar huis te mogen.** De instantie moet het bevestigen, en hij moet ook de hulp aan zijn huisgenoten niet in de weg staan. De rechter kijkt daarbij naar alles wat
er sinds het verbod is gebeurd. -/
theorem art2_lid9_elkeEis (a b m na : Bool) : (art2_lid9_kanIntrekken a b m = true ↔ a = true ∧ b = true ∧ m = true) ∧ art6_lid2_teltMee na = true := by cases a <;> cases b <;> cases m <;> exact ⟨by decide, rfl⟩

end Wetgeving.WetTijdelijkHuisverbod
