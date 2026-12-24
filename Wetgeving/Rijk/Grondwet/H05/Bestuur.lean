import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.Grondwet.H03.Werkwijze

/-!
# Grondwet, art. 103–111: noodrecht, geld, wetboeken en openbaarheid

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-! ## Art. 103: uitzonderingstoestanden -/

/-- Art. 103 lid 1: de wet "bepaalt in welke gevallen" een uitzonderingstoestand kan worden afgekondigd en wijst die toestand
aan. Afkondigen gebeurt bij koninklijk besluit. -/
@[artikel "103" 1]
def art103_lid1_afkondiging (gevalBij aangewezenBij : Grondslag) (bijKoninklijkBesluit veiligheid : Bool) : Bool :=
  bijDeWet gevalBij && bijDeWet aangewezenBij && bijKoninklijkBesluit && veiligheid

/-- Art. 103 lid 1, slot: de wet "regelt de gevolgen". -/
@[artikel "103" 1]
def art103_lid1_gevolgen : Opdracht := ⟨.regelen, true⟩

vereist CoordinatiewetUitzonderingstoestanden art "1" voor art103_lid1_afkondiging omdat "beperkte en algemene noodtoestand"

/-- Een onderdeel van de Grondwet waarvan men in nood zou willen afwijken. -/
@[artikel "103" 2]
inductive Grondwetsonderdeel where
  /-- Bevoegdheden van de besturen van provincies, gemeenten, Caribische openbare lichamen en waterschappen. -/
  | bevoegdhedenDecentraal
  /-- Een lid van een artikel. Heeft het artikel geen leden, dan is `lid` 1. -/
  | bepaling (artikel lid : Nat)
  deriving DecidableEq, Repr

/-- Art. 103 lid 2: waarvan kan worden afgeweken. Bij art. 6 alleen "voor zover dit de uitoefening buiten gebouwen en besloten
plaatsen [...] betreft"; `buiten` zegt of daar sprake van is. -/
@[artikel "103" 2]
def art103_lid2_afwijkingMogelijk (buiten : Bool) : Grondwetsonderdeel → Bool
  | .bevoegdhedenDecentraal => true
  | .bepaling a l =>
    (a == 6 && buiten) || a == 7 || a == 8 || a == 9 || (a == 12 && (l == 2 || l == 3)) || a == 13 ||
      (a == 113 && (l == 1 || l == 3))

/-- Van de grondrechten in hoofdstuk 1 staan er zes op de lijst. Gelijke behandeling, petitie, privacy, het lichaam, eigendom,
vrijheid, het strafrechtelijk legaliteitsbeginsel en het eerlijk proces staan er niet op. -/
theorem art103_lid2_grondrechten :
    ((List.range' 1 23).filter fun a => (List.range' 1 8).any fun l => art103_lid2_afwijkingMogelijk true (.bepaling a l)) =
      [6, 7, 8, 9, 12, 13] := by decide

/-- In een woning kan ook in nood niet zonder grondslag worden binnengetreden: alleen de vormvereisten van art. 12 lid 2 en 3
kunnen vervallen, lid 1 niet. -/
theorem art103_lid2_woning (b : Bool) : art103_lid2_afwijkingMogelijk b (.bepaling 12 1) = false ∧
    art103_lid2_afwijkingMogelijk b (.bepaling 12 2) = true ∧ art103_lid2_afwijkingMogelijk b (.bepaling 12 3) = true := by
  cases b <;> decide

/-- Een ander dan de rechter kan in nood een vrijheidsstraf opleggen (art. 113 lid 3), maar de doodstraf blijft verboden
(art. 114) en strafbaarheid met terugwerkende kracht ook (art. 16). -/
theorem art103_lid2_straffen (b : Bool) : art103_lid2_afwijkingMogelijk b (.bepaling 113 3) = true ∧
    art103_lid2_afwijkingMogelijk b (.bepaling 114 1) = false ∧ art103_lid2_afwijkingMogelijk b (.bepaling 16 1) = false := by
  cases b <;> decide

/-- Art. 103 lid 3: na de afkondiging beslissen de Staten-Generaal "terstond" en daarna telkens wanneer zij dat nodig oordelen.
`stemmingen` zijn hun achtereenvolgende besluiten over voortduren (voor = voortduren). De toestand duurt zolang de regering hem
niet opheft en elke stemming voor voortduren uitvalt. -/
@[artikel "103" 3]
def art103_lid3_duurtVoort (opgehevenBijKB : Bool) (stemmingen : List (Stemming × Stemming)) : Bool :=
  !opgehevenBijKB && !stemmingen.isEmpty && stemmingen.all fun (t, e) => art67_lid2_aangenomen (verenigd t e)

vereist CoordinatiewetUitzonderingstoestanden art "3" voor art103_lid3_duurtVoort omdat "opheffing door de Staten-Generaal"

/-- Eén besluit tegen voortduren is genoeg, ook als eerdere besluiten ervoor waren. -/
example : art103_lid3_duurtVoort false [(⟨150, 150, 100, 50⟩, ⟨75, 75, 50, 25⟩), (⟨150, 150, 60, 90⟩, ⟨75, 75, 30, 45⟩)] = false := by
  decide

/-! ## Art. 104–106: belastingen, begroting en geld -/

/-- Wat het Rijk heft. -/
@[artikel "104"]
inductive Rijksheffing where
  | belasting | andereHeffing
  deriving DecidableEq, Repr

/-- Art. 104: belastingen "uit kracht van een wet", andere heffingen "bij de wet geregeld". -/
@[artikel "104"]
def art104_grondslag : Rijksheffing → Wetsterm
  | .belasting => .bijOfKrachtens
  | .andereHeffing => .regelen

vereist AlgemeneWetInzakeRijksbelastingen voor art104_grondslag omdat "heffing van rijksbelastingen"

/-- Zonder wet geen heffing, welke naam die ook heeft. -/
theorem art104_nietZonderWet (h : Rijksheffing) : (art104_grondslag h).toegestaan .geen = false := by cases h <;> rfl

/-- Art. 105 lid 1: de begroting wordt "bij de wet vastgesteld". -/
@[artikel "105" 1]
def art105_lid1_begroting : Opdracht := ⟨.wetZelf, true⟩

/-- Art. 105 lid 2: de voorstellen van algemene begrotingswetten worden ingediend "op het in artikel 65 bedoelde tijdstip", dus op
Prinsjesdag. `bijWetBepaald` is de eerdere dag die de wet kan aanwijzen. -/
@[artikel "105" 2]
def art105_lid2_tijdig (jaar : Nat) (bijWetBepaald : Option Dag) (ingediend : Dag) : Bool :=
  decide (ingediend = art65_dag jaar bijWetBepaald)

vereist Comptabiliteitswet2016 art "2.23" voor art105_lid2_tijdig omdat "indiening op de derde dinsdag van september"

example : art105_lid2_tijdig 2023 none (Datum.nr ⟨2023, 9, 19⟩) = true := by decide

/-- Art. 105 lid 3 en 4: verantwoording volgens de wet, en regels over het beheer van de financiën. -/
@[artikel "105" 3]
def art105_lid3_verantwoording : Opdracht := ⟨.regelen, true⟩

@[inherit_doc art105_lid3_verantwoording, artikel "105" 4]
def art105_lid4_beheer : Opdracht := ⟨.regelen, true⟩

/-- Art. 105 lid 3, tweede zin: de rekening gaat naar de Staten-Generaal nadat de Rekenkamer haar heeft goedgekeurd. -/
@[artikel "105" 3]
def art105_lid3_rekeningOverlegbaar (goedgekeurdDoorRekenkamer : Bool) : Bool := goedgekeurdDoorRekenkamer

vereist Comptabiliteitswet2016 art "7.15" voor art105_lid3_rekeningOverlegbaar omdat "verklaring van goedkeuring door de Rekenkamer"

/-- Art. 106: "De wet regelt het geldstelsel." -/
@[artikel "106"]
def art106_geldstelsel : Opdracht := ⟨.regelen, true⟩

/-! ## Art. 107–111: wetboeken, ambtenaren, openbaarheid en ridderorden -/

/-- De rechtsgebieden van art. 107. -/
@[artikel "107"]
inductive Rechtsgebied where
  | burgerlijkRecht | strafrecht | burgerlijkProcesrecht | strafprocesrecht | bestuursrecht
  deriving DecidableEq, Repr

/-- Hoe een rechtsgebied moet worden vastgelegd. -/
@[artikel "107"]
inductive Codificatie where
  /-- In een algemeen wetboek, met bepaalde onderwerpen in afzonderlijke wetten. -/
  | algemeenWetboek
  /-- Algemene regels; een wetboek is niet voorgeschreven. -/
  | algemeneRegels
  deriving DecidableEq, Repr

/-- Art. 107 lid 1 en 2. -/
@[artikel "107" 1, artikel "107" 2]
def art107_codificatie : Rechtsgebied → Codificatie
  | .bestuursrecht => .algemeneRegels
  | _ => .algemeenWetboek

vereist BurgerlijkWetboek voor art107_codificatie omdat "burgerlijk recht"
vereist WetboekVanBurgerlijkeRechtsvordering voor art107_codificatie omdat "burgerlijk procesrecht"
vereist WetboekVanStrafrecht voor art107_codificatie omdat "strafrecht"
vereist WetboekVanStrafvordering voor art107_codificatie omdat "strafprocesrecht"
vereist AlgemeneWetBestuursrecht voor art107_codificatie omdat "algemene regels van bestuursrecht"

/-- Art. 109: rechtspositie, bescherming bij de arbeid en medezeggenschap van ambtenaren. -/
@[artikel "109"]
def art109_ambtenaren : Opdracht := ⟨.regelen, true⟩

vereist Ambtenarenwet2017 voor art109_ambtenaren omdat "rechtspositie van ambtenaren"

/-- Art. 110: "De overheid betracht bij de uitvoering van haar taak openbaarheid volgens regels bij de wet te stellen." -/
@[artikel "110"]
def art110_openbaarheid : Adressaat × Opdracht := (.overheid, ⟨.regelen, true⟩)

vereist WetOpenOverheid art "1.1" voor art110_openbaarheid omdat "recht op toegang tot publieke informatie"

/-- Art. 111: "Ridderorden worden bij de wet ingesteld." -/
@[artikel "111"]
def art111_ridderorden : Opdracht := ⟨.wetZelf, false⟩

/-- Een ridderorde bij koninklijk besluit instellen mag dus niet. -/
example : art111_ridderorden.nageleefd (some .krachtensWet) = false := rfl

end Wetgeving.Grondwet
