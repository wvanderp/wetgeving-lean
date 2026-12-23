import wetgeving.Basis.Looptijd
import wetgeving.Gemeentewet.H09.Raad

/-!
# Beleidsregels gedragsaanwijzing ernstige woonoverlast (CVDR489221/1)

Beleidsregels van de burgemeester van 3 april 2018 (Gemeenteblad 2018, 72546), op grond van
art. 151d Gemeentewet en APV 2:79. Gelden op 9 februari 2024. APV 2:79 lid 2 verwijst naar de
instrumenten "in de aanpak woonoverlast". De beleidsregels werken die aanpak uit in § 1.6, 2 en
3.2 en verwijzen verder naar een actieplan en een gereedschapskist.
-/

namespace Wetgeving.AanpakWoonoverlastNissewaard

/-- § 3.2: de andere, minder ingrijpende middelen. De opsomming is niet uitputtend
("bijvoorbeeld"). -/
inductive Middel where
  | gesprekOverlastgeverEnOmwonende
  | onderlingeAfspraken
  | gesprekOfAfsprakenMetProfessionals
  | buurtbemiddelingOfMediation
  | bestuurlijkeWaarschuwing
  | privaatrechtelijkeGedragsaanwijzingHuur
  | civielrechtelijkeProcedure
  | strafrechtelijkOptreden
  /-- Een ander instrument uit de gereedschapskist (§ 2.3); de inhoud daarvan is niet
  gepubliceerd. -/
  | anderUitGereedschapskist
  deriving DecidableEq, Repr

/-- § 1.6: de treden van het de-escalatiemodel. -/
inductive Trede where
  | zelfOplossen | bestuurlijkeWaarschuwing | gedragsaanwijzing | huisverbod | uithuisplaatsing
  deriving DecidableEq, Repr

/-- De volgorde van de treden. -/
def Trede.rang : Trede → Nat
  | .zelfOplossen => 1 | .bestuurlijkeWaarschuwing => 2 | .gedragsaanwijzing => 3
  | .huisverbod => 4 | .uithuisplaatsing => 5

/-- § 1.6: de volgende trede. -/
def Trede.volgende : Trede → Option Trede
  | .zelfOplossen => some .bestuurlijkeWaarschuwing
  | .bestuurlijkeWaarschuwing => some .gedragsaanwijzing
  | .gedragsaanwijzing => some .huisverbod
  | .huisverbod => some .uithuisplaatsing
  | .uithuisplaatsing => none

/-- § 3.3: wat onder "woning of bijbehorend erf of de onmiddellijke nabijheid" valt. -/
inductive Plek where
  /-- Eengezinswoning, appartement, woonwagen, woonschip, woonkeet of andere woonruimte. -/
  | woonruimte
  | bijbehorendErf
  /-- Trappenhal, portiek of gezamenlijke kelder bij de wooneenheid. -/
  | gezamenlijkeRuimte
  /-- Trottoir of straat ter hoogte van of vlak bij de woning. -/
  | straatVlakbij
  | elders
  deriving DecidableEq, Repr

/-- § 3.3: de gedraging valt binnen het bereik. -/
def par3_3_binnenBereik : Plek → Bool
  | .elders => false
  | _ => true

/-- § 3.4: wie gebruiker is. Een huur- of eigendomsrelatie is niet nodig. -/
structure Betrokkene where
  /-- Bewoont de woning feitelijk (ook een kraker). -/
  bewoontFeitelijk : Bool := false
  /-- Geeft de woning tegen betaling in gebruik. -/
  geeftTegenBetalingInGebruik : Bool := false
  /-- De feitelijke gebruiker staat als ingezetene met een adres in de gemeente in de
  basisregistratie personen. -/
  gebruikerIngezeteneInGemeente : Bool := false
  deriving DecidableEq, Repr

/-- § 3.4, naar art. 151d lid 1 Gemeentewet: gebruiker, of verhuurder aan iemand die niet als
ingezetene is ingeschreven. Koppelpunt voor `gebruikerOfVerhuurderInZinVan151d` in APV 2:79. -/
def par3_4_gebruiker (b : Betrokkene) : Bool :=
  b.bewoontFeitelijk || (b.geeftTegenBetalingInGebruik && !b.gebruikerIngezeteneInGemeente)

/-- Het dossier (§ 4) waarop de burgemeester beslist. -/
structure Dossier where
  /-- De middelen die al zijn ingezet. -/
  ingezet : List Middel
  /-- De ernstige en herhaaldelijke hinder duurt ondanks die middelen voort. -/
  hinderDuurtVoort : Bool
  /-- Er is redelijkerwijs geen andere passende wijze om de hinder tegen te gaan (oordeel). -/
  geenAnderePassendeWijze : Bool
  deriving DecidableEq, Repr

/-- Koppelpunt voor `andereInstrumentenZonderResultaat` in APV 2:79 lid 2: er zijn instrumenten
uit de aanpak ingezet en die hebben niet geholpen. -/
def par3_instrumentenZonderResultaat (d : Dossier) : Bool := !d.ingezet.isEmpty && d.hinderDuurtVoort

/-- § 3.2: een gedragsaanwijzing kan als er geen andere passende wijze is, "dan wel" als de inzet
van passende maatregelen niet doeltreffend is. -/
def par3_2_kanBeoordelen (d : Dossier) : Bool :=
  d.geenAnderePassendeWijze || par3_instrumentenZonderResultaat d

/-- § 5: het uitgangspunt dat eerst een bestuurlijke waarschuwing is gegeven. -/
def par5_waarschuwingGegeven (d : Dossier) : Bool := d.ingezet.contains .bestuurlijkeWaarschuwing

/-- § 6: huisverbod van tien dagen, te verlengen met ten hoogste achttien dagen. -/
def par6_huisverbodDagen : Nat := 10
def par6_verlengingMaximum : Nat := 18

/-- § 10: de dag na bekendmaking (9 april 2018), zonder einddatum. -/
def par10_looptijd : Looptijd := ⟨⟨2018, 4, 10⟩, none⟩

/-- Koppelpunt voor APV 2:79 lid 5: op de peildatum zijn er beleidsregels. -/
theorem par10_geldtOpPeildatum : par10_looptijd.geldtOp peildatum = true := by decide

/-- § 6 blijft binnen art. 151d lid 3 Gemeentewet: 10 + 18 dagen is precies vier weken. -/
theorem par6_past151d :
    par6_huisverbodDagen = Gemeentewet.art151d_lid3_verbodDagen ∧
    par6_huisverbodDagen + par6_verlengingMaximum = Gemeentewet.art151d_lid3_maximumDagen ∧
    Gemeentewet.art151d_lid3_looptijdToegestaan (par6_huisverbodDagen + par6_verlengingMaximum)
      true = true := by decide

/-- § 1.6: elke volgende trede is ingrijpender. -/
theorem par1_6_escalatie (a b : Trede) (h : a.volgende = some b) : b.rang = a.rang + 1 := by
  cases a <;> simp [Trede.volgende] at h <;> subst h <;> rfl

/-- **Bevinding.** § 3.2 is ruimer dan APV 2:79 lid 2. Is er geen andere passende wijze maar is
ook nog niets geprobeerd, dan kan volgens het beleid een gedragsaanwijzing worden beoordeeld;
de APV eist dat andere instrumenten zijn ingezet. -/
theorem par3_2_ruimerDanAPV :
    ∃ d : Dossier, par3_2_kanBeoordelen d = true ∧ par3_instrumentenZonderResultaat d = false :=
  ⟨⟨[], true, true⟩, by decide, by decide⟩

/-- Een kraker is gebruiker; een verhuurder van een ingeschreven huurder niet. -/
example : par3_4_gebruiker { bewoontFeitelijk := true } = true ∧
    par3_4_gebruiker
      { geeftTegenBetalingInGebruik := true, gebruikerIngezeteneInGemeente := true } = false := by
  decide

end Wetgeving.AanpakWoonoverlastNissewaard
