import Basis.Verwijzing
import Wetgeving.Rijk.BesluitBouwwerkenLeefomgeving.H01.Begrippen

/-!
# Bbl, art. 2.1, 2.6, 2.31, 3.1, 3.5, 4.1, 6.1 en 7.1: toepassing op (drijvende) bouwwerken

Bron: BWBR0041297, toestand van 18 december 2026. Voor APV 5:25 lid 3 (ligplaats van een vaartuig): "situaties
waarin wordt voorzien door het Besluit bouwwerken leefomgeving".
-/

namespace Wetgeving.BesluitBouwwerkenLeefomgeving

open Wetgeving.Omgevingswet (Constructie art1_1_bouwwerk)

/-- Wat er met het bouwwerk gebeurt. -/
inductive Bouwwerkactiviteit where
  /-- Hoofdstuk 3: een bestaand bouwwerk in stand houden. -/
  | inStandHouden
  /-- Hoofdstuk 4: een nieuw bouwwerk bouwen. -/
  | nieuwbouw
  /-- Hoofdstuk 5: verbouwen, verplaatsen of van functie wijzigen. -/
  | verbouwOfVerplaatsing
  /-- Hoofdstuk 6: gebruik. -/
  | gebruik
  /-- Hoofdstuk 7: bouw- en sloopwerkzaamheden. -/
  | bouwOfSloopwerkzaamheden
  deriving DecidableEq, Repr

/-- Feiten over een object op het water of op het land. -/
structure DrijvendObject where
  constructie : Constructie
  drijft : Bool := true
  woonfunctie : Bool := false
  /-- Ontstaan door functiewijziging van een schip (art. 2.31), zoals een woonschip in een oude
  schuit. -/
  uitSchipOntstaan : Bool := false


/-- Art. 2.31: het bouwwerk is een woonschip dat uit een schip is ontstaan. -/
@[artikel "2.31"]
def art2_31_uitgezonderdWoonschip (o : DrijvendObject) : Bool :=
  art1_1_bouwwerk o.constructie && o.drijft && o.woonfunctie && o.uitSchipOntstaan

/-- Art. 3.1–7.1 met art. 2.31: gelden de inhoudelijke regels van het hoofdstuk voor dit bouwwerk?
Voor het woonschip van art. 2.31 vallen de hoofdstukken 3 tot en met 5 weg. -/
@[artikel "2.31"]
def art2_31_hoofdstukGeldt (o : DrijvendObject) : Bouwwerkactiviteit → Bool
  | .inStandHouden | .nieuwbouw | .verbouwOfVerplaatsing =>
      art1_1_bouwwerk o.constructie && !art2_31_uitgezonderdWoonschip o
  | .gebruik | .bouwOfSloopwerkzaamheden => art1_1_bouwwerk o.constructie

/-- Art. 3.5 blijft ook voor het woonschip van art. 2.31 gelden: de specifieke zorgplicht voor
bestaande bouwwerken. -/
@[artikel "3.5"]
def art3_5_zorgplicht (o : DrijvendObject) : Bool := art1_1_bouwwerk o.constructie

/-- Koppelpunt voor APV 5:25 lid 3. Interpretatie: het Bbl voorziet in de situatie zodra het
vaartuig een bouwwerk is, want dan gelden er regels voor het in stand houden en gebruiken ervan
(art. 3.5 en 6.1). Een strengere lezing, dat het Bbl over de *ligplaats* moet gaan, zou deze
uitzondering leeg maken: het Bbl stelt daar geen regel over. -/
def vaartuig_voorziet (o : DrijvendObject) : Bool := art3_5_zorgplicht o

/-- Een varend schip waarop iemand woont is geen bouwwerk: het Bbl voorziet niet en APV 5:25 blijft
gelden. Ligt het er permanent zonder nog te varen, dan voorziet het Bbl wel. -/
theorem vaartuig_varend_en_liggend_woonschip :
    let varend : Constructie :=
      { constructieVanEnigeOmvang := true, vindtSteunInOfOpGrond := true,
        bedoeldOmTerPlaatseTeFunctioneren := true, schipGebruiktVoorVerblijf := true,
        bestemdVoorVaart := true, gebruiktVoorVaart := true }
    vaartuig_voorziet { constructie := varend, woonfunctie := true } = false ∧
    vaartuig_voorziet { constructie := { varend with gebruiktVoorVaart := false },
                        woonfunctie := true, uitSchipOntstaan := true } = true := by decide

/-- Voor het woonschip van art. 2.31 gelden de bouwtechnische regels voor bestaande bouw niet, maar
de zorgplicht en de regels over gebruik wel. -/
theorem art2_31_zorgplicht_blijft (o : DrijvendObject)
    (h : art2_31_uitgezonderdWoonschip o = true) :
    art2_31_hoofdstukGeldt o .inStandHouden = false ∧ art3_5_zorgplicht o = true ∧
      art2_31_hoofdstukGeldt o .gebruik = true := by
  have hb : art1_1_bouwwerk o.constructie = true := by
    simp only [art2_31_uitgezonderdWoonschip, Bool.and_eq_true] at h; exact h.1.1.1
  simp [art2_31_hoofdstukGeldt, art3_5_zorgplicht, h, hb]

/-- Een voertuig of los voorwerp dat geen bouwwerk is, valt nooit onder het Bbl. -/
theorem art2_1_alleen_bouwwerken (o : DrijvendObject)
    (h : art1_1_bouwwerk o.constructie = false) (a : Bouwwerkactiviteit) :
    art2_31_hoofdstukGeldt o a = false := by
  cases a <;> simp [art2_31_hoofdstukGeldt, h]

end Wetgeving.BesluitBouwwerkenLeefomgeving
