"""Shared, deterministic records for the two isolated requirement jobs."""

import hashlib
import json
import os


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact(obj, keys):
    require(
        type(obj) is dict and set(obj) == set(keys.split()), "invalid record fields"
    )


def unique(pairs):
    out = {}
    for key, v in pairs:
        require(key not in out, "duplicate JSON key")
        out[key] = v
    return out


def encoded(obj):
    return (
        json.dumps(
            obj,
            ensure_ascii=False,
            sort_keys=True,
            separators=(",", ":"),
            allow_nan=False,
        )
        + "\n"
    ).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decode(data):
    require(len(data) <= 8_000_000, "input exceeds size limit")
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def read_json(path):
    return decode(path.read_bytes())


def pinned_json(path, expected):
    data = path.read_bytes()
    require(digest(data) == expected, "independent SHA-256 mismatch")
    return decode(data)


def write_new(path, data):
    with os.fdopen(
        os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb"
    ) as f:
        f.write(data)
