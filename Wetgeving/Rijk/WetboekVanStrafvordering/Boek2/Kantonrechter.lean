import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Politierechter

/-!
# Wetboek van Strafvordering, Boek 2, titel VIII: de kantonrechter (art. 382–398)

Vonnis, afstand en voorlezing lopen gelijk met de politierechter en staan in `Boek2.Politierechter`.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht

/-- Een strafbaar feit, voor de vraag of de kantonrechter bevoegd is (art. 382). -/
@[artikel "382"]
inductive Kantonfeit where
  /-- Een misdrijf uit het Wetboek van Strafrecht. -/
  | misdrijf (a : Artikelnr)
  /-- Een overtreding uit het Wetboek van Strafrecht; `onder1`: onderdeel 1° (bij art. 468). -/
  | overtredingSr (a : Artikelnr) (onder1 : Bool)
  /-- Een belastingovertreding; `parkeren`: art. 225 Gemeentewet. -/
  | belasting (parkeren : Bool)
  /-- Een feit uit de Opiumwet; of het een overtreding is, zegt art. 13 van die wet. -/
  | opiumwet (bepaling : Opiumwet.Strafbepaling)
  /-- Art. 19 Wet afbreking zwangerschap. -/
  | zwangerschap
  | andereOvertreding
  deriving DecidableEq, Repr

/-- Art. 382 onder b, 1°–5°: is deze overtreding uitgezonderd? `andereRechter`: een wet wijst een andere rechter aan. -/
@[artikel "382"]
def Kantonfeit.uitgezonderd (andereRechter : Bool) : Kantonfeit → Bool
  | .overtredingSr a onder1 => andereRechter || (srs!"447c, 447d, 465 t/m 467").bevat a || (a == sr!"468" && onder1)
  | .belasting parkeren => andereRechter || !parkeren
  | .opiumwet b => andereRechter || b == .art10 1 || b == .art11 1
  | .zwangerschap => true
  | .andereOvertreding => andereRechter
  | .misdrijf _ => false

/-- **Art. 382: gaat de zaak naar de kantonrechter?** Overtredingen, met uitzonderingen; van de misdrijven alleen stroperij (art. 314 Sr) door een
meerderjarige. Een minderjarige met een samenhangend misdrijf of uitgezonderde overtreding gaat naar de kinderrechter. -/
@[artikel "382"]
def Kantonfeit.kantonrechter (leeftijd : Nat) (andereRechter samenhangMinderjarige : Bool) (f : Kantonfeit) : Bool :=
  match f with
  | .misdrijf a => a == sr!"314" && decide (18 ≤ leeftijd)
  | .opiumwet b => !Opiumwet.art13_misdrijf b && !Kantonfeit.uitgezonderd andereRechter (.opiumwet b) &&
      !(decide (leeftijd < 18) && samenhangMinderjarige)
  | f => !f.uitgezonderd andereRechter && !(decide (leeftijd < 18) && samenhangMinderjarige)

/-- Stroperij is het enige misdrijf voor de kantonrechter. -/
theorem art382_alleenStroperij (a : Artikelnr) (l : Nat) (r s : Bool) (h : (Kantonfeit.misdrijf a).kantonrechter l r s = true) : a = sr!"314" := by
  simp only [Kantonfeit.kantonrechter, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Een gewone overtreding, zoals van een gemeentelijke verordening, gaat naar de kantonrechter; ook een parkeerbelasting, maar geen andere belasting. -/
theorem art382_voorbeelden (l : Nat) (h : 18 ≤ l) : Kantonfeit.andereOvertreding.kantonrechter l false false = true ∧
    (Kantonfeit.belasting true).kantonrechter l false false = true ∧ (Kantonfeit.belasting false).kantonrechter l false false = false := by
  have : ¬ l < 18 := by omega
  simp [Kantonfeit.kantonrechter, Kantonfeit.uitgezonderd]

/-- **Eén soort drugszaak gaat naar de kantonrechter: art. 10b lid 1 Opiumwet**, een stof van lijst IA zonder opzet. Art. 382 onder b, 3°
zondert alleen art. 10 lid 1 en 11 lid 1 uit. De nieuwe overtreding van art. 10b lid 1 (art. 13 Opiumwet) ontbreekt daar. De rest is
misdrijf en was al geen zaak voor de kantonrechter. Een minderjarige met een samenhangend misdrijf gaat ook hier naar de kinderrechter. -/
theorem art382_opiumwet (b : Opiumwet.Strafbepaling) (l : Nat) (r s : Bool) :
    (Kantonfeit.opiumwet b).kantonrechter l r s = (b == .art10b 1 && !r && !(decide (l < 18) && s)) := by
  simp only [Kantonfeit.kantonrechter, Kantonfeit.uitgezonderd]
  unfold Opiumwet.art13_misdrijf
  split
  · simp
  · cases r <;> simp <;> rfl
  · simp
  · simp_all

/-- Hoe de zaak bij de kantonrechter komt (art. 383). -/
@[artikel "383"]
inductive Aanbrengen where
  | oproeping
  | dagvaarding
  deriving DecidableEq, Repr

/-- Art. 384, 385 lid 1 en 388: oproepen kan alleen bij heterdaad door een opsporingsambtenaar, tenzij bij AMvB uitgesloten. De officier van justitie en
de minister geven voorschriften. -/
@[artikel "383", artikel "384" 1, artikel "384" 2, artikel "385" 1, artikel "388" 1, artikel "388" 2]
def Aanbrengen.mogelijk (heterdaad uitgeslotenBijAmvb : Bool) : Aanbrengen → Bool
  | .oproeping => heterdaad && !uitgeslotenBijAmvb
  | .dagvaarding => true

/-- Art. 385 lid 2–4: weigeren helpt niet: het tijdstip van weigering geldt als uitreiking. -/
@[artikel "385" 2, artikel "385" 3, artikel "385" 4]
def art385_uitgereikt (aangeboden aangenomen geweigerd : Bool) : Bool := aangeboden && (aangenomen || geweigerd)

/-- Art. 385 lid 5: na aanhouding op heterdaad nog dezelfde dag voor de kantonrechter; de aanvulling vooraf en vertegenwoordiging gelden dan niet. -/
@[artikel "385" 5]
def art385_zelfdeDag (aangehoudenArt53 : Bool) : Bool := aangehoudenArt53

/-- Art. 386 en 393: een korte aanduiding volstaat, wordt aangevuld en ligt tien dagen vooraf ter inzage; op de zitting volgt een nadere opgave, die als
dagvaarding geldt. -/
@[artikel "386" 1, artikel "386" 2, artikel "386" 3, artikel "393" 1, artikel "393" 2]
def art386_terInzage (zitting : Dag) : Dag := zitting - 10

/-- Art. 387 en 390 lid 3: intrekken kan tot de zitting begint, ook mondeling; uitgenodigde getuigen horen het. -/
@[artikel "387", artikel "390" 3]
def art387_intrekken (zittingBegonnen : Bool) : Bool := !zittingBegonnen

/-- Art. 390 lid 1 en 2: bij een zaak op dezelfde dag nodigt de opsporingsambtenaar getuigen uit; de kopie gaat in het dossier. -/
@[artikel "390" 1, artikel "390" 2]
def art390_uitnodigen (zelfdeDag : Bool) : Bool := zelfdeDag

/-- Art. 392: een in persoon uitgereikte oproeping werkt als een in persoon betekende dagvaarding, voor verstek, mededeling (art. 366) en beroep
(art. 408). -/
@[artikel "392" 1, artikel "392" 2]
def art392_bekendheid (oproepingInPersoon : Bool) : Zittingsbekendheid := { inPersoonBetekend := oproepingInPersoon }

/-- **Wie een oproeping op straat weigert, weet van de zitting** en heeft na het vonnis veertien dagen voor hoger beroep, zonder mededeling. -/
theorem art392_geweigerd (aanwezig : Bool) : art366_betekenen false aanwezig (art392_bekendheid (art385_uitgereikt true false true)) = false := by
  cases aanwezig <;> rfl

/-! ## De uitzonderingen van art. 398 -/

/-- Art. 398 onder 1°: bij bevelen tot handhaving van de openbare orde twee dagen, of drie of meer tot er één gewone werkdag in zit; anders de gewone
tien. `vrij d`: zaterdag, zondag of algemeen erkende feestdag. Uitkomst: de eerst mogelijke zittingsdag, gezocht in ten hoogste `n` stappen. -/
@[artikel "398"]
def art398_eersteZitting (vrij : Dag → Bool) (betekend : Dag) : Nat → Nat → Dag
  | 0, k => betekend + k + 1
  | n + 1, k => if 2 ≤ k && (List.range k).any (fun i => !vrij (betekend + i + 1)) then betekend + k + 1
      else art398_eersteZitting vrij betekend n (k + 1)

set_option maxRecDepth 8000 in
/-- Betekend op vrijdag 9 februari 2024: zaterdag en zondag tellen, maar er moet een werkdag bij; de zitting kan pas op dinsdag 13 februari. -/
example : art398_eersteZitting (fun d => (Kalender.weekdag d).isWeekend) (Datum.nr ⟨2024, 2, 9⟩) 10 2 =
    (Datum.nr ⟨2024, 2, 13⟩) := by decide

/-- Art. 398 onder 2°: bij een overtreding mag een advocaat of schriftelijk gemachtigde hem vertegenwoordigen, tenzij hij zelf moet komen. -/
@[artikel "398"]
def art398_vertegenwoordiging (misdrijf bevelInPersoon advocaatGevolmachtigd schriftelijkGemachtigd : Bool) : Bool :=
  !misdrijf && !bevelInPersoon && (advocaatGevolmachtigd || schriftelijkGemachtigd)

/-- Welke regels bij de kantonrechter niet gelden (art. 398 onder 3°, 10° en 14°). -/
@[artikel "398"]
inductive Kantonuitzondering where
  /-- 3° -/ | voordracht
  /-- 3° -/ | voorlopigeHechtenis
  /-- 3° -/ | bezwaarDagvaarding
  /-- 10° -/ | officierBijUitspraak
  deriving DecidableEq, Repr

/-- Art. 398 onder 14°: de mededeling van art. 366 volgt alleen bij een voorwaardelijke straf, vrijheidsstraf of ontzetting/ontzegging. -/
@[artikel "398"]
def art398_mededeling (voorwaardelijk vrijheidsstraf ontzettingOfOntzegging : Bool) (vrijspraak aanwezig : Bool) (z : Zittingsbekendheid) : Bool :=
  (voorwaardelijk || vrijheidsstraf || ontzettingOfOntzegging) && art366_betekenen vrijspraak aanwezig z

/-- **Een bij verstek opgelegde geldboete van de kantonrechter wordt niet betekend**, ook niet als de verdachte van niets wist. Hij merkt het pas bij de
inning; dan begint zijn beroepstermijn (art. 408 lid 2). -/
theorem art398_boeteOnbekend : art398_mededeling false false false false false {} = false ∧ art366_betekenen false false {} = true := by decide

end Wetgeving.WetboekVanStrafvordering
