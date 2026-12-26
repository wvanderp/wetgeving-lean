import Basis.Tijd
import Basis.Verwijzing
import Wetgeving.Europa.Procedureverordening.H03.Afdoening
import Wetgeving.Europa.Procedureverordening.H06.Toepassing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Wet arbeid vreemdelingen, art. 6, 8 en 12: de tewerkstellingsvergunning aanvragen, weigeren en intrekken

Bron: BWBR0007149, toestand 12 juni 2026. <https://wetten.overheid.nl/BWBR0007149/2026-06-12>

Art. 6 lid 2, art. 8 lid 1 onder e 3° en art. 12 lid 3 zijn nieuw sinds 12 juni 2026 (Stb. 2026, 127, art. IV). Voor deze wet is er geen overgangsrecht. De
Procedureverordening zelf geldt alleen voor asielaanvragen vanaf die dag (art. 79 lid 3); een oudere aanvraag wordt dus nooit "versneld behandeld
overeenkomstig artikel 42". Wie op overdracht aan een andere lidstaat wacht, valt wel meteen onder de nieuwe regel.
-/

namespace Wetgeving.WetArbeidVreemdelingen

open Procedureverordening (Versnellingsgrond art42_versneld art79_lid3_procedurerecht)
open Vreemdelingenwet2000 (Verblijf art8_gronden)

/-- De weigeringsgronden van art. 8 lid 1. -/
@[artikel "8" 1]
inductive Weigeringsgrond where
  /-- a: er is prioriteitgenietend aanbod. -/
  | a
  /-- b: de vacature is niet vijf weken eerder gemeld. -/
  | b
  /-- c: te weinig inspanningen van de werkgever. -/
  | c
  /-- d: arbeidsvoorwaarden onder het vereiste niveau. -/
  | d
  /-- e: de verblijfsrechtelijke positie van de vreemdeling. -/
  | e
  /-- f: minder dan het minimumloon per maand. -/
  | f
  /-- g: aangewezen werkzaamheden, zoals seksuele handelingen. -/
  | g
  /-- h: de limiet van art. 5a is bereikt. -/
  | h
  deriving DecidableEq, Repr

/-- Alle weigeringsgronden. -/
def Weigeringsgrond.alle : List Weigeringsgrond := [.a, .b, .c, .d, .e, .f, .g, .h]

/-- Art. 8 lid 2: welke gronden buiten toepassing kunnen blijven voor een asielzoeker met een document. -/
@[artikel "8" 2]
def art8_lid2_nietToegepast : List Weigeringsgrond := [.a, .b, .c, .f, .h]

/-- De gronden a–f van art. 42 lid 1 van de Procedureverordening, die art. 8 en 12 noemen. -/
@[artikel "8" 1, artikel "12" 3]
def telt42 : Versnellingsgrond → Bool
  | .nietTerZake | .ongeloofwaardig | .misleiding | .vertraging | .veiligLandVanHerkomst | .gevaar => true
  | .volgendVerzoek | .onrechtmatigBinnenEnLaat | .rechtmatigBinnenEnLaat | .laagErkenningspercentage => false

/-- Een asielaanvraag, voor zover art. 8 en 12 ernaar vragen. -/
structure Asielaanvraag where
  ingediend : Dag
  nietBegeleideMinderjarige : Bool := false
  /-- De gronden waarop de aanvraag versneld wordt behandeld. -/
  versneldWegens : List Versnellingsgrond := []
  deriving DecidableEq, Repr

/-- De aanvraag wordt versneld behandeld overeenkomstig art. 42 lid 1 onder a–f. -/
def Asielaanvraag.versneldAtotF (x : Asielaanvraag) : Bool :=
  art79_lid3_procedurerecht x.ingediend == .verordening && art42_versneld x.nietBegeleideMinderjarige (x.versneldWegens.filter telt42)

/-- Art. 8 lid 1 onder e 3°: deze asielzoeker krijgt geen vergunning. Hij wacht op overdracht aan een andere lidstaat (art. 8 onder m van de
Vreemdelingenwet 2000), of zijn aanvraag wordt versneld behandeld. -/
@[artikel "8" 1]
def art8_lid1_e3_weigeren (v : Verblijf) (d : Dag) (aanvraag : Option Asielaanvraag) : Bool :=
  aanvraag.any fun x => (art8_gronden v d).contains .m || x.versneldAtotF

/-- Art. 12 lid 3: een verleende vergunning *wordt* dan ingetrokken. -/
@[artikel "12" 3]
def art12_lid3_intrekken (v : Verblijf) (d : Dag) (aanvraag : Option Asielaanvraag) : Bool := art8_lid1_e3_weigeren v d aanvraag

/-- Hoe vrij de minister is. -/
inductive Bevoegdheid where
  | kan | moet
  deriving DecidableEq, Repr

/-- De redenen om een tewerkstellingsvergunning in te trekken. -/
@[artikel "12" 1, artikel "12" 3]
inductive Intrekkingsgrond where
  /-- Lid 1 onder a. -/
  | onjuisteGegevens
  /-- Lid 1 onder b; lid 2: voor wie op bezwaar of beroep wacht, kan de minister hiervan afwijken. -/
  | verblijfGeweigerd
  /-- Lid 1 onder c. -/
  | geenGebruik
  /-- Lid 3. -/
  | kansarmeAsielaanvraag
  deriving DecidableEq, Repr

/-- Art. 12 lid 1 en 3: alleen bij lid 3 is er geen keuze. -/
@[artikel "12" 1, artikel "12" 3]
def Intrekkingsgrond.bevoegdheid : Intrekkingsgrond → Bevoegdheid
  | .kansarmeAsielaanvraag => .moet
  | _ => .kan

/-- **Wie geen verblijf krijgt, kan de tewerkstellingsvergunning soms houden; wie uit een veilig land komt en nog op de eerste beslissing wacht, raakt haar
altijd kwijt.** -/
theorem art12_afweging (d : Dag) (hd : Procedureverordening.art79_lid2_vanaf.nr ≤ d) :
    Intrekkingsgrond.verblijfGeweigerd.bevoegdheid = .kan ∧ Intrekkingsgrond.kansarmeAsielaanvraag.bevoegdheid = .moet ∧
      art12_lid3_intrekken { status := .andere, procedure := some (.asielaanvraag {}) } d
        (some { ingediend := d, versneldWegens := [.veiligLandVanHerkomst] }) = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [art12_lid3_intrekken, art8_lid1_e3_weigeren, Asielaanvraag.versneldAtotF, art79_lid3_procedurerecht, Nat.not_lt.2 hd, art42_versneld, telt42]

/-- **Rechtmatig verblijf is niet genoeg om te mogen werken.** Een asielzoeker uit een veilig land verblijft tijdens de aanvraag rechtmatig (grond f), maar zijn
werkgever krijgt geen vergunning. -/
theorem art8_lid1_e3_ondanksVerblijf (d : Dag) (hd : Procedureverordening.art79_lid2_vanaf.nr ≤ d) :
    let v : Verblijf := { status := .andere, procedure := some (.asielaanvraag {}) }
    art8_gronden v d = [.f] ∧ art8_lid1_e3_weigeren v d (some { ingediend := d, versneldWegens := [.veiligLandVanHerkomst] }) = true :=
  ⟨rfl, (art12_afweging d hd).2.2⟩

/-- **Niet elke versnelde aanvraag sluit werk uit.** Wie zich te laat meldde, een volgend verzoek doet of uit een land komt dat zelden bescherming krijgt (g–j),
kan nog een vergunning krijgen. -/
theorem art8_lid1_e3_nietGtotJ (v : Verblijf) (d i : Dag) (m : Bool) (h : (art8_gronden v d).contains .m = false) :
    art8_lid1_e3_weigeren v d
      (some ⟨i, m, [.volgendVerzoek, .onrechtmatigBinnenEnLaat, .rechtmatigBinnenEnLaat, .laagErkenningspercentage]⟩) = false := by
  simp only [art8_lid1_e3_weigeren, Option.any_some, h, Bool.false_or]
  simp [Asielaanvraag.versneldAtotF, art42_versneld, telt42]

/-- **De nieuwe regel treft een oude aanvraag alleen bij overdracht aan een andere lidstaat.** Voor een aanvraag van vóór 12 juni 2026 telt de versnelde procedure niet. -/
theorem art8_lid1_e3_oudeAanvraag (v : Verblijf) (d : Dag) (x : Asielaanvraag) (h : x.ingediend < Procedureverordening.art79_lid2_vanaf.nr) :
    art8_lid1_e3_weigeren v d (some x) = (art8_gronden v d).contains .m := by
  have : x.versneldAtotF = false := by simp [Asielaanvraag.versneldAtotF, art79_lid3_procedurerecht, h]
  simp [art8_lid1_e3_weigeren, this]

/-- Wie op overdracht aan een andere lidstaat wacht, krijgt geen werkvergunning, wanneer hij ook asiel vroeg. -/
theorem art8_lid1_e3_overdracht (d : Dag) (x : Asielaanvraag) :
    art8_lid1_e3_weigeren { status := .andere, wachtOpDublinoverdracht := true } d (some x) = true := by
  have : (art8_gronden { status := .andere, wachtOpDublinoverdracht := true } d).contains .m = true := rfl
  simp only [art8_lid1_e3_weigeren, Option.any_some, this, Bool.true_or]

/-- Art. 6 lid 1: wie de vergunning aanvraagt. -/
@[artikel "6" 1]
inductive Aanvrager where
  | werkgever | vreemdeling
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 en 2: de werkgever vraagt aan, en mag daarbij het burgerservicenummer gebruiken in gevallen die een AMvB aanwijst. -/
@[artikel "6" 1, artikel "6" 2]
def art6_lid2_bsnGebruik (w : Aanvrager) (gevalAangewezen : Bool) : Bool := w == .werkgever && gevalAangewezen

/-- Zonder aanwijzing in een AMvB mag de werkgever het nummer niet op deze grond gebruiken. In het Besluit uitvoering Wav 2022 staat er nog geen. -/
theorem art6_lid2_zonderAmvb (w : Aanvrager) : art6_lid2_bsnGebruik w false = false := by cases w <;> rfl

/-- Art. 6 lid 3: de laatste dag om te beslissen, vijf weken na ontvangst. Tot 12 juni 2026 was dit lid 2. -/
@[artikel "6" 3]
def art6_lid3_uiterlijk (ontvangst : Dag) : Dag := ontvangst + weken 5

/-- De termijn is zo lang als de tijd dat de vacature vooraf gemeld moet zijn (art. 8 lid 1 onder b): samen tien weken. -/
theorem art6_lid3_samenMetMelding (melding : Dag) : art6_lid3_uiterlijk (melding + weken 5) = melding + weken 10 := by
  simp [art6_lid3_uiterlijk, weken]

end Wetgeving.WetArbeidVreemdelingen
